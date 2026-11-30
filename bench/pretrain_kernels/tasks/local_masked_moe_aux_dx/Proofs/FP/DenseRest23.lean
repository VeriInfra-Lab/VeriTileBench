import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRestSources
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph (singleton_scatter_zero)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def runOriginal23 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original23.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal23 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "vmul_1") (out : 1 ≤ b "vsum_5") :
    Safety.traceSafeList (model rest) b original23.surfaceBody s := by
  simp [original23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal23 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_5" ∨ 1 ≤ i) :
    (runOriginal23 rest s).val.mem r i=s.mem r i := by
  simp only [runOriginal23]
  rw [singleton_scatter_zero]
  exact FP.DenseRoundtrip.dense_frame 1 "vsum_5" _ _ r i outside

#axiomsClean safeOriginal23
#axiomsClean frameOriginal23

def runCandidate23 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate23.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate23 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "candidate_vmul_2") (out : 1 ≤ b "candidate_vsum_6") :
    Safety.traceSafeList (model rest) b candidate23.surfaceBody s := by
  simp [candidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate23 (rest : Algebra Word) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_6" ∨ 1 ≤ i) :
    (runCandidate23 rest s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  rw [singleton_scatter_zero]
  exact FP.DenseRoundtrip.dense_frame 1 "candidate_vsum_6" _ _ r i outside

#axiomsClean safeCandidate23
#axiomsClean frameCandidate23

theorem values23 (rest : Algebra Word) (s t : State Word)
    (same0 : ∀ off, off < 16 → s.mem "vmul_1" off=t.mem "candidate_vmul_2" off)
    (j : Fin 1) :
    (runOriginal23 rest s).val.mem "vsum_5" j.val =
      (runCandidate23 rest t).val.mem "candidate_vsum_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal23,runCandidate23]
  rw [singleton_scatter_zero, singleton_scatter_zero]
  rw [FP.PointwiseScratch.dense_at 1 "vsum_5" _ _ _ inside,
      FP.PointwiseScratch.dense_at 1 "candidate_vsum_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values23

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
