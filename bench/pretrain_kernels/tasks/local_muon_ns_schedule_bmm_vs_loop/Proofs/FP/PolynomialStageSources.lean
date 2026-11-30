import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.GramStages
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import VeriTile.Triton.DSL
import VeriTile.Meta.StatementAudit
import Lean

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.PolynomialStageSources
open Lean Meta Elab Term VeriTile Triton

declare_syntax_cat muonCoefficientReplacement
syntax term " => " term : muonCoefficientReplacement
syntax "muon_coefficient_template " "[" muonCoefficientReplacement,* "]" "(" term ")" : term

/-- Build a proof template using the source literal's already inferred dtype.
Each instantiated stage is still compared to the fixed source AST. -/
elab_rules : term
  | `(muon_coefficient_template [$[$patches],*] ($source)) => do
    let body ← withRef source <| elabTermEnsuringType source (mkConst ``ComputeKernel)
    synthesizeSyntheticMVarsNoPostponing
    let body ← instantiateMVars body
    let entries ← patches.mapM fun patch => do
      let `(muonCoefficientReplacement| $key:term => $value:term) := patch
        | throwUnsupportedSyntax
      let key ← withRef key <| elabTermEnsuringType key (mkConst ``Real)
      let value ← withRef value <| elabTermEnsuringType value (mkConst ``Real)
      pure (key, value)
    synthesizeSyntheticMVarsNoPostponing
    let entries ← entries.mapM fun (key, value) => do
      pure (← instantiateMVars key, ← instantiateMVars value)
    return body.replace fun e =>
      if e.isAppOf ``Op.const || e.isAppOf ``Op.constFloat then
        match e with
        | .app fn payload => (entries.find? fun entry => entry.1 == payload).map fun entry =>
            Expr.app fn entry.2
        | _ => none
      else none


open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

structure Coefficients where
  square : ℝ
  entry : ℝ
  update : ℝ

def coefficients (iteration : Fin 10) : Coefficients :=
  if iteration.val < 8 then ⟨2.0315, -4.775, 3.4445⟩ else ⟨0.5, -1.5, 2.0⟩

def originalSquare (c : Coefficients) (stem : String) (vmm_ptr vaddmm_ptr : RegionName) : ComputeKernel :=
  muon_coefficient_template [2.0315 => c.square, (-4.775) => c.entry] (
  muon_register_template [
    "r7_row" => stem ++ "_row", "r7_col" => stem ++ "_col", "r7_lane" => stem ++ "_lane",
    "r7_left" => stem ++ "_left", "r7_right" => stem ++ "_right", "r7_value" => stem ++ "_value"]
  (triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(128))
    r7_lane = tl.arange($(128))
    r7_left = tl.load($(vmm_ptr) + (((r7_row[:, None] % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.bfloat16)
    r7_right = tl.load($(vmm_ptr) + (((r7_lane[:, None] % $(128)) * $(128)) + (r7_col[None, :] % $(128))), dtype=tl.bfloat16)
    r7_value = tl.dot(r7_left, r7_right)
    r7_value = r7_value * 2.0315
    r7_value = r7_value + tl.load($(vmm_ptr) + (((r7_row[:, None] % $(128)) * $(128)) + (r7_col[None, :] % $(128))), dtype=tl.bfloat16) * -4.775
    r7_value = r7_value.to(tl.bfloat16)
    tl.store($(vaddmm_ptr) + ((r7_row[:, None] * $(128)) + r7_col[None, :]), r7_value)
  }))

def candidateSquare (c : Coefficients) (stem : String) (candidate_vbmm_ptr candidate_vbaddbmm_ptr : RegionName) : ComputeKernel :=
  muon_coefficient_template [2.0315 => c.square, (-4.775) => c.entry] (
  muon_register_template [
    "r6_row" => stem ++ "_row", "r6_col" => stem ++ "_col", "r6_lane" => stem ++ "_lane",
    "r6_left" => stem ++ "_left", "r6_right" => stem ++ "_right", "r6_value" => stem ++ "_value",
    "r6_group" => stem ++ "_group"]
  (triton {
    r6_row = tl.arange($(128))
    r6_col = tl.arange($(128))
    r6_lane = tl.arange($(128))
    for r6_group in range($(4)) {
      r6_left = tl.load($(candidate_vbmm_ptr) + (((((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r6_right = tl.load($(candidate_vbmm_ptr) + (((((((r6_group % $(4)) * $(16384)) + (r6_lane[:, None] * $(128)) + r6_col[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r6_group % $(4)) * $(16384)) + (r6_lane[:, None] * $(128)) + r6_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r6_group % $(4)) * $(16384)) + (r6_lane[:, None] * $(128)) + r6_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r6_value = tl.dot(r6_left, r6_right)
      r6_value = r6_value * 2.0315
      r6_value = r6_value + tl.load($(candidate_vbmm_ptr) + (((((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_col[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r6_group % $(4)) * $(16384)) + (r6_row[:, None] * $(128)) + r6_col[None, :]) % $(128))), dtype=tl.bfloat16) * -4.775
      r6_value = r6_value.to(tl.bfloat16)
      tl.store($(candidate_vbaddbmm_ptr) + ((r6_group * $(16384)) + (r6_row[:, None] * $(128)) + r6_col[None, :]), r6_value)
    }
  }))

def originalUpdate (c : Coefficients) (stem : String) (vaddmm_ptr vdiv_ptr vaddmm_1_ptr : RegionName) : ComputeKernel :=
  muon_coefficient_template [3.4445 => c.update] (
  muon_register_template [
    "r8_row" => stem ++ "_row", "r8_col" => stem ++ "_col", "r8_lane" => stem ++ "_lane",
    "r8_left" => stem ++ "_left", "r8_right" => stem ++ "_right", "r8_value" => stem ++ "_value"]
  (triton {
    r8_row = tl.arange($(128))
    r8_col = tl.arange($(256))
    r8_lane = tl.arange($(128))
    r8_left = tl.load($(vaddmm_ptr) + (((r8_row[:, None] % $(128)) * $(128)) + (r8_lane[None, :] % $(128))), dtype=tl.bfloat16)
    r8_right = tl.load($(vdiv_ptr) + (((r8_lane[:, None] % $(128)) * $(256)) + (r8_col[None, :] % $(256))), dtype=tl.bfloat16)
    r8_value = tl.dot(r8_left, r8_right)
    r8_value = r8_value + tl.load($(vdiv_ptr) + (((r8_row[:, None] % $(128)) * $(256)) + (r8_col[None, :] % $(256))), dtype=tl.bfloat16) * 3.4445
    r8_value = r8_value.to(tl.bfloat16)
    tl.store($(vaddmm_1_ptr) + ((r8_row[:, None] * $(256)) + r8_col[None, :]), r8_value)
  }))

def candidateUpdate (c : Coefficients) (stem : String)
    (candidate_vbaddbmm_ptr candidate_vdiv_ptr candidate_vbaddbmm_1_ptr : RegionName) : ComputeKernel :=
  muon_coefficient_template [3.4445 => c.update] (
  muon_register_template [
    "r7_row" => stem ++ "_row", "r7_col" => stem ++ "_col", "r7_lane" => stem ++ "_lane",
    "r7_left" => stem ++ "_left", "r7_right" => stem ++ "_right", "r7_value" => stem ++ "_value",
    "r7_group" => stem ++ "_group"]
  (triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(256))
    r7_lane = tl.arange($(128))
    for r7_group in range($(4)) {
      r7_left = tl.load($(candidate_vbaddbmm_ptr) + (((r7_group % $(4)) * $(16384)) + ((r7_row[:, None] % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.bfloat16)
      r7_right = tl.load($(candidate_vdiv_ptr) + (((r7_group % $(4)) * $(32768)) + ((r7_lane[:, None] % $(128)) * $(256)) + (r7_col[None, :] % $(256))), dtype=tl.bfloat16)
      r7_value = tl.dot(r7_left, r7_right)
      r7_value = r7_value + tl.load($(candidate_vdiv_ptr) + (((r7_group % $(4)) * $(32768)) + ((r7_row[:, None] % $(128)) * $(256)) + (r7_col[None, :] % $(256))), dtype=tl.bfloat16) * 3.4445
      r7_value = r7_value.to(tl.bfloat16)
      tl.store($(candidate_vbaddbmm_1_ptr) + ((r7_group * $(32768)) + (r7_row[:, None] * $(256)) + r7_col[None, :]), r7_value)
    }
  }))


def originalSquareOutput (g : Fin 4) (k : Fin 10) : RegionName :=
  GramStages.scratch "vaddmm" (20 * g.val + 2 * k.val)

def candidateSquareOutput (k : Fin 10) : RegionName :=
  GramStages.scratch "candidate_vbaddbmm" (2 * k.val)

def originalUpdateOutput (g : Fin 4) (k : Fin 10) : RegionName :=
  GramStages.scratch "vaddmm" (20 * g.val + 2 * k.val + 1)

def candidateUpdateOutput (k : Fin 10) : RegionName :=
  GramStages.scratch "candidate_vbaddbmm" (2 * k.val + 1)

theorem original_square_source (g : Fin 4) (k : Fin 10) :
    (originalSquare (coefficients k) ("r" ++ toString (GramStages.originalIndex g k + 1))
      (GramStages.originalOutput g k) (originalSquareOutput g k)).surfaceBody =
      StageSources.originalStages[GramStages.originalIndex g k + 1]! := by
  fin_cases g <;> fin_cases k <;> rfl

theorem candidate_square_source (k : Fin 10) :
    (candidateSquare (coefficients k) ("r" ++ toString (GramStages.candidateIndex k + 1))
      (GramStages.candidateOutput k) (candidateSquareOutput k)).surfaceBody =
      StageSources.candidateStages[GramStages.candidateIndex k + 1]! := by
  fin_cases k <;> rfl

theorem original_update_source (g : Fin 4) (k : Fin 10) :
    (originalUpdate (coefficients k) ("r" ++ toString (GramStages.originalIndex g k + 2))
      (originalSquareOutput g k) (GramStages.originalInput g k) (originalUpdateOutput g k)).surfaceBody =
      StageSources.originalStages[GramStages.originalIndex g k + 2]! := by
  fin_cases g <;> fin_cases k <;> rfl

theorem candidate_update_source (k : Fin 10) :
    (candidateUpdate (coefficients k) ("r" ++ toString (GramStages.candidateIndex k + 2))
      (candidateSquareOutput k) (GramStages.candidateInput k) (candidateUpdateOutput k)).surfaceBody =
      StageSources.candidateStages[GramStages.candidateIndex k + 2]! := by
  fin_cases k <;> rfl

#axiomsClean original_square_source
#axiomsClean candidate_square_source
#axiomsClean original_update_source
#axiomsClean candidate_update_source

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.PolynomialStageSources
