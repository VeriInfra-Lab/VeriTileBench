import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateGram

open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

def source : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  triton {
    r5_row = tl.arange($(128))
    r5_col = tl.arange($(128))
    r5_lane = tl.arange($(256))
    for r5_group in range($(4)) {
      r5_left = tl.load($(candidate_vdiv_ptr) + (((((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) / $(32768)) % $(4)) * $(32768)) + ((((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) / $(256)) % $(128)) * $(256)) + ((((r5_group % $(4)) * $(32768)) + (r5_row[:, None] * $(256)) + r5_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r5_right = tl.load($(candidate_vdiv_ptr) + (((((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) / $(32768)) % $(4)) * $(32768)) + (((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) % $(128)) * $(256)) + (((((r5_group % $(4)) * $(32768)) + (r5_lane[:, None] * $(128)) + r5_col[None, :]) / $(128)) % $(256))), dtype=tl.bfloat16)
      r5_value = tl.dot(r5_left, r5_right)
      r5_value = r5_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_ptr) + ((r5_group * $(16384)) + (r5_row[:, None] * $(128)) + r5_col[None, :]), r5_value)
    }
  }

theorem source_exact : source.surfaceBody = StageSources.candidateStages[5]! := rfl

def indices := source.surfaceBody.take 3

def groupBody : List ComputeStmt :=
  match source.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem group_loop :
    source.surfaceBody =
      indices ++ [.forRangeDyn "r5_group" (.constNat 0) (.constNat 4) (.constNat 1) groupBody] := rfl

def withIndices {α : Type} (s : State α) : State α :=
  ((s.setReg "r5_row" .nat [128] (fun i => i.1.val)).setReg
    "r5_col" .nat [128] (fun i => i.1.val)).setReg
      "r5_lane" .nat [256] (fun i => i.1.val)

structure Indexed {α : Type} (s : State α) : Prop where
  row : s.regs .nat [128] "r5_row" = some (fun i => i.1.val)
  col : s.regs .nat [128] "r5_col" = some (fun i => i.1.val)
  lane : s.regs .nat [256] "r5_lane" = some (fun i => i.1.val)

theorem indices_ready {α : Type} (s : State α) : Indexed (withIndices s) := by
  constructor <;> simp [withIndices, State.setReg]

theorem indices_trace {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName → Nat)
    (s : State α) : Trace M b indices s (withIndices s) := by
  constructor
  · simp [indices, source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
      evalOp_unfold, State.setReg, withIndices, Option.bind]
  · simp [indices, source, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      run, step, evalExpr, evalComputeOp, evalOp_unfold, Option.bind]

theorem left_layout (g : Fin 4) (r : Fin 128) (k : Fin 256) :
    let a := g.val % 4 * 32768 + r.val * 256 + k.val
    (a / 32768 % 4) * 32768 + (a / 256 % 128) * 256 + a % 256 =
      g.val * 32768 + r.val * 256 + k.val := by
  have hg := g.isLt
  have hr := r.isLt
  have hk := k.isLt
  dsimp only
  omega

theorem right_layout (g : Fin 4) (k : Fin 256) (c : Fin 128) :
    let a := g.val % 4 * 32768 + k.val * 128 + c.val
    (a / 32768 % 4) * 32768 + (a % 128) * 256 + a / 128 % 256 =
      g.val * 32768 + c.val * 256 + k.val := by
  have hg := g.isLt
  have hk := k.isLt
  have hc := c.isLt
  dsimp only
  omega

#axiomsClean source_exact
#axiomsClean group_loop
#axiomsClean indices_trace
#axiomsClean left_layout
#axiomsClean right_layout

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateGram
