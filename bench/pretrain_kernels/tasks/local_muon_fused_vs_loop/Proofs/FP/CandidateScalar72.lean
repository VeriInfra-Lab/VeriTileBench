import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar72

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vfma_2_ptr : RegionName := "candidate_vfma_2"
  triton {
    r72_z = tl.arange($(rows))
    r72_value = tl.fma(tl.cast(-0.03249615361854385, tl.float32), tl.cast(tl.load($(candidate_vto_copy_7_ptr) + ((((r72_z / $(35904)) % $(3)) * $(35904)) + (((r72_z / $(cols)) % $(35904/cols)) * $(cols)) + (r72_z % $(cols))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vto_copy_6_ptr) + ((((r72_z / $(35904)) % $(3)) * $(35904)) + (((r72_z / $(cols)) % $(35904/cols)) * $(cols)) + (r72_z % $(cols))), dtype=tl.float32), tl.float32))
    r72_value = r72_value.to(tl.float32)
    r72_value = tl.broadcast_to(r72_value, [$(rows)])
    tl.store($(candidate_vfma_2_ptr) + r72_z, r72_value)
  }

theorem narrow_source : (code 107712 136).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[72]! := rfl

theorem wide_source : (code 107712 264).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[72]! := rfl

def execute (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows cols).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, fma_fp32]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (b : RegionName → Nat)
    (read0 : 107712 ≤ b "candidate_vto_copy_7")
    (read1 : 107712 ≤ b "candidate_vto_copy_6")
    (out : rows ≤ b "candidate_vfma_2") :
    Safety.traceSafeList (model rest) b (code rows cols).surfaceBody s := by
  rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, fma_fp32, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro j
    try have indexBound := j.isLt
    first
    | exact j.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vfma_2" ∨ rows ≤ i) :
    (execute rest rows cols s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "candidate_vfma_2" _ _ r i outside

theorem words (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (x0 : Word) (x1 : Word)
    (source0 : ∀ i < 107712, s.mem "candidate_vto_copy_7" i = Cell.mk .real x0)
    (source1 : ∀ i < 107712, s.mem "candidate_vto_copy_6" i = Cell.mk .real x1)
    : ∀ i < rows, (execute rest rows cols s).val.mem "candidate_vfma_2" i =
      Cell.mk .real (store32 (FP.fma .ieeeValue updateScale x0.f32 x1.f32)) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows "candidate_vfma_2" _ _ i inside]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk]
  rw [source0 _ (CandidateInputCopy.input_address i cols layout),
      source1 _ (CandidateInputCopy.input_address i cols layout)]
  try simp only [Cell.read_same]
  all_goals
    first
    | rfl
    | norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
        (show FloatDType.real ≠ .bf16 from by decide),
        (show FloatDType.fp32 ≠ .bf16 from by decide)] <;> rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar72
