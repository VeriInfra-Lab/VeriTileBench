import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateSquareAffine

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def source : ComputeKernel :=
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vbaddbmm_ptr : RegionName := "candidate_vbaddbmm"
  triton {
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
  }

theorem source_exact : source.surfaceBody = StageSources.candidateStages[6]! := rfl

def indices := source.surfaceBody.take 3

def groupBody : List ComputeStmt :=
  match source.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem group_loop :
    source.surfaceBody =
      indices ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 4) (.constNat 1) groupBody] := rfl

def withIndices {α : Type} (s : State α) : State α :=
  ((s.setReg "r6_row" .nat [128] (fun i => i.1.val)).setReg
    "r6_col" .nat [128] (fun i => i.1.val)).setReg
      "r6_lane" .nat [128] (fun i => i.1.val)

structure Indexed {α : Type} (s : State α) : Prop where
  row : s.regs .nat [128] "r6_row" = some (fun i => i.1.val)
  col : s.regs .nat [128] "r6_col" = some (fun i => i.1.val)
  lane : s.regs .nat [128] "r6_lane" = some (fun i => i.1.val)

theorem indices_ready {α : Type} (s : State α) : Indexed (withIndices s) := by
  constructor <;> simp [withIndices, State.setReg]

theorem indices_trace {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName → Nat)
    (s : State α) : Trace M b indices s (withIndices s) := by
  constructor
  · simp [indices,source,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,State.setReg,withIndices,Option.bind]
  · simp [indices,source,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind]

theorem matrix_layout (g : Fin 4) (row col : Fin 128) :
    let a := g.val % 4 * 16384 + row.val * 128 + col.val
    a / 16384 % 4 * 16384 + a / 128 % 128 * 128 + a % 128 =
      g.val * 16384 + row.val * 128 + col.val := by
  have group := g.isLt
  have boundedRow := row.isLt
  have boundedCol := col.isLt
  dsimp only
  omega

#axiomsClean source_exact
#axiomsClean group_loop
#axiomsClean indices_trace
#axiomsClean matrix_layout

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateSquareAffine
