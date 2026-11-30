import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vsum_2_ptr : RegionName := "vsum_2"
  triton {
    z = tl.arange($(1))
    value = tl.load($(vsum_2_ptr) + $(0), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(1)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal17_exact : widthOriginal17 1=original17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1≤b "vsum_2") (fit : rows≤1) (out : 1≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact (Nat.zero_lt_succ 0).trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ 1 ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  have misses : r ≠ "out" ∨ ∀ j : TileIndex [1], j ∈ TileShape.allIndices [1] → i ≠ 0 := by
    rcases outside with h | h
    · exact Or.inl h
    · exact Or.inr (fun _ _ => by omega)
  exact State.scatter_frame "out" (fun (_ : TileIndex [1]) => 0) _ _ r i misses _

#axiomsClean widthOriginal17_exact
#axiomsClean safeOriginal17
#axiomsClean frameOriginal17
end
end VeriTile.Triton.FP.ChunkedLM
