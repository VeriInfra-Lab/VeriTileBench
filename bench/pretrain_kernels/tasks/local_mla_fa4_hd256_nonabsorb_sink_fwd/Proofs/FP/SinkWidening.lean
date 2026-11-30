import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkWidening
open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open SinkPreparation (model)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def originalCode (rows : Nat) : ComputeKernel :=
  let vcat_4_ptr : RegionName := "vcat_4"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  triton {
    r60_z = tl.arange($(rows))
    r60_value = tl.load($(vcat_4_ptr) + ((((r60_z / $(132096)) % $(2)) * $(132096)) + (((r60_z / $(16512)) % $(8)) * $(16512)) + (((r60_z / $(129)) % $(128)) * $(129)) + (r60_z % $(129))), dtype=tl.bfloat16)
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(rows)])
    tl.store($(vto_copy_22_ptr) + r60_z, r60_value)
  }

theorem original_source :
    (originalCode 264192).surfaceBody = StageSources.originalStages[60]! := rfl

def runOriginal (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (originalCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeOriginal (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (fit : rows ≤ 264192)
    (input : 264192 ≤ bounds "vcat_4") (output : rows ≤ bounds "vto_copy_22") :
    Safety.traceSafeList (model rest) bounds (originalCode rows).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le output
    | exact inside.trans_le (fit.trans input)
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameOriginal (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vto_copy_22" ∨ rows ≤ i) :
    (runOriginal rest rows s).val.mem r i = s.mem r i := by
  simp only [runOriginal]
  exact DenseRoundtrip.dense_frame rows "vto_copy_22" _ _ r i outside

theorem original_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 264192) (i : Nat) (inside : i < rows) (word : FP.Value .bf16)
    (value : s.mem "vcat_4" i = Cell.mk .bf16 (store16 word)) :
    (runOriginal rest rows s).val.mem "vto_copy_22" i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue word)) := by
  have bounded : i < 264192 := inside.trans_le fit
  simp only [runOriginal]
  rw [PointwiseScratch.dense_at rows "vto_copy_22" _ _ _ inside]
  try dsimp only
  have addr : i / 132096 % 2 * 132096 + i / 16512 % 8 * 16512 +
      i / 129 % 128 * 129 + i % 129 = i := by omega
  rw [addr, value]
  rfl

#axiomsClean original_source
#axiomsClean safeOriginal
#axiomsClean frameOriginal
#axiomsClean original_at

def candidateFirstCode (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(candidate_vto_copy_14_ptr) + r63_z, dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(candidate_vto_copy_24_ptr) + r63_z, r63_value)
  }

theorem candidateFirst_source :
    (candidateFirstCode 8).surfaceBody = StageSources.candidateStages[63]! := rfl

def runCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (candidateFirstCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateFirstCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (fit : rows ≤ 8)
    (input : 8 ≤ bounds "candidate_vto_copy_14") (output : rows ≤ bounds "candidate_vto_copy_24") :
    Safety.traceSafeList (model rest) bounds (candidateFirstCode rows).surfaceBody s := by
  simp [candidateFirstCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le output
    | exact inside.trans_le (fit.trans input)
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_24" ∨ rows ≤ i) :
    (runCandidateFirst rest rows s).val.mem r i = s.mem r i := by
  simp only [runCandidateFirst]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_24" _ _ r i outside

theorem candidateFirst_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8) (i : Nat) (inside : i < rows) (word : FP.Value .bf16)
    (value : s.mem "candidate_vto_copy_14" i = Cell.mk .bf16 (store16 word)) :
    (runCandidateFirst rest rows s).val.mem "candidate_vto_copy_24" i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue word)) := by
  have bounded : i < 8 := inside.trans_le fit
  simp only [runCandidateFirst]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ _ inside]
  try dsimp only
  rw [value]
  rfl

#axiomsClean candidateFirst_source
#axiomsClean safeCandidateFirst
#axiomsClean frameCandidateFirst
#axiomsClean candidateFirst_at

def candidateSecondCode (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r76_z = tl.arange($(rows))
    r76_value = tl.load($(candidate_vto_copy_14_ptr) + r76_z, dtype=tl.bfloat16)
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(rows)])
    tl.store($(candidate_vto_copy_28_ptr) + r76_z, r76_value)
  }

theorem candidateSecond_source :
    (candidateSecondCode 8).surfaceBody = StageSources.candidateStages[76]! := rfl

def runCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (candidateSecondCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSecondCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (fit : rows ≤ 8)
    (input : 8 ≤ bounds "candidate_vto_copy_14") (output : rows ≤ bounds "candidate_vto_copy_28") :
    Safety.traceSafeList (model rest) bounds (candidateSecondCode rows).surfaceBody s := by
  simp [candidateSecondCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le output
    | exact inside.trans_le (fit.trans input)
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_28" ∨ rows ≤ i) :
    (runCandidateSecond rest rows s).val.mem r i = s.mem r i := by
  simp only [runCandidateSecond]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_28" _ _ r i outside

theorem candidateSecond_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8) (i : Nat) (inside : i < rows) (word : FP.Value .bf16)
    (value : s.mem "candidate_vto_copy_14" i = Cell.mk .bf16 (store16 word)) :
    (runCandidateSecond rest rows s).val.mem "candidate_vto_copy_28" i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue word)) := by
  have bounded : i < 8 := inside.trans_le fit
  simp only [runCandidateSecond]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_28" _ _ _ inside]
  try dsimp only
  rw [value]
  rfl

#axiomsClean candidateSecond_source
#axiomsClean safeCandidateSecond
#axiomsClean frameCandidateSecond
#axiomsClean candidateSecond_at

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkWidening
