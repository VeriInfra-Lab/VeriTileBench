import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateClamp

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateDivide

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Bench.PretrainKernels

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (wide : Bool) (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  match wide with
  | Bool.false => triton {
    r11_z = tl.arange($(rows))
    r11_value = (tl.load($(candidate_vto_copy_3_ptr) + ((((r11_z / $(35904)) % $(3)) * $(35904)) + ((r11_z % $(264)) * $(136)) + ((r11_z / $(264)) % $(136))), dtype=tl.bfloat16) / tl.load($(candidate_vclamp_min_ptr) + ((r11_z / $(35904)) % $(3)), dtype=tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vdiv_ptr) + r11_z, r11_value)
    }
  | Bool.true => triton {
    r11_z = tl.arange($(rows))
    r11_value = (tl.load($(candidate_vto_copy_3_ptr) + ((((r11_z / $(35904)) % $(3)) * $(35904)) + (((r11_z / $(264)) % $(136)) * $(264)) + (r11_z % $(264))), dtype=tl.bfloat16) / tl.load($(candidate_vclamp_min_ptr) + ((r11_z / $(35904)) % $(3)), dtype=tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vdiv_ptr) + r11_z, r11_value)
    }

theorem narrow_source : (code Bool.false 107712).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[11]! := rfl

theorem wide_source : (code Bool.true 107712).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[11]! := rfl

def execute (rest : Algebra Word) (wide : Bool) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code wide rows).surfaceBody s = some t} := by
  cases wide
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (wide : Bool) (rows : Nat) (s : State Word)
    (b : RegionName → Nat) (values : 107712 ≤ b "candidate_vto_copy_3")
    (norms : 3 ≤ b "candidate_vclamp_min") (output : rows ≤ b "candidate_vdiv") :
    Safety.traceSafeList (model rest) b (code wide rows).surfaceBody s := by
  cases wide <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
      Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) values
    | exact Nat.lt_of_lt_of_le (by omega) norms

theorem frame (rest : Algebra Word) (wide : Bool) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vdiv" ∨ rows ≤ i) :
    (execute rest wide rows s).val.mem r i = s.mem r i := by
  cases wide <;> simp only [execute] <;>
    exact DenseRoundtrip.dense_frame rows "candidate_vdiv" _ _ r i outside

private theorem divided_cell (rest : Algebra Word) (p q : Option ComputeDType) (s : State Word)
    (i j : Nat)
    (value : s.mem "candidate_vto_copy_3" i = Cell.mk .bf16 (store16 candidateMomentum))
    (floor : s.mem "candidate_vclamp_min" j = Cell.mk .bf16 (store16 epsilon)) :
    Cell.mk .bf16 ((model rest).cast q .real .bf16
      ((model rest).binary p .real .div
        ((model rest).cast p .bf16 .real ((s.mem "candidate_vto_copy_3" i).read .bf16))
        ((model rest).cast p .bf16 .real ((s.mem "candidate_vclamp_min" j).read .bf16)))) =
      Cell.mk .bf16 (store16 candidateStart) := by
  simp only [value, floor, Cell.read_same]
  rfl

theorem words (rest : Algebra Word) (wide : Bool) (rows : Nat) (s : State Word)
    (values : ∀ i < 107712, s.mem "candidate_vto_copy_3" i = Cell.mk .bf16 (store16 candidateMomentum))
    (norms : ∀ i < 3, s.mem "candidate_vclamp_min" i = Cell.mk .bf16 (store16 epsilon)) :
    ∀ i < rows, (execute rest wide rows s).val.mem "candidate_vdiv" i =
      Cell.mk .bf16 (store16 candidateStart) := by
  cases wide <;> intro i inside <;> simp only [execute] <;>
    rw [PointwiseScratch.dense_at rows "candidate_vdiv" _ _ i inside]
  all_goals
    refine divided_cell rest _ _ s _ _ (values _ ?_) (norms _ ?_) <;> omega

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateDivide
