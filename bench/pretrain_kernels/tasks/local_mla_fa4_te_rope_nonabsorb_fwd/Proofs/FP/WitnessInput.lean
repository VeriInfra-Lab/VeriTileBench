import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ExactPortBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (inputVals linear_cell queryProjection queryHeads keyProjection keyHeads tokens)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

abbrev io := IO.FP.io Word

/-- The two programs receive the same sparse head coefficients and token rows. -/
abbrev inputs : io.Inputs := inputVals
abbrev sample := VeriTile.Triton.FP.NonAbsorbWideScore.sample

abbrev bounds := BufferBounds.bounds

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample := by
  intro i j _
  fin_cases i
  · change TileIndex [131072] at j
    change Cell.mk .real (store32 (queryProjection (TileShape.linearIndex [131072] j))) =
      Cell.mk .real (store32 (queryProjection j.1.val))
    rw [linear_cell]
  · rfl
  · change TileIndex [393216] at j
    change Cell.mk .real (store32 (queryHeads (TileShape.linearIndex [393216] j))) =
      Cell.mk .real (store32 (queryHeads j.1.val))
    rw [linear_cell]
  · change TileIndex [163840] at j
    change Cell.mk .real (store32 (keyProjection (TileShape.linearIndex [163840] j))) =
      Cell.mk .real (store32 (keyProjection j.1.val))
    rw [linear_cell]
  · rfl
  · change TileIndex [524288] at j
    change Cell.mk .real (store32 (keyHeads (TileShape.linearIndex [524288] j))) =
      Cell.mk .real (store32 (keyHeads j.1.val))
    rw [linear_cell]
  · rfl
  · change TileIndex [131072] at j
    change Cell.mk .bf16 (store16 (tokens (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (store16 (tokens j.1.val))
    rw [linear_cell]

#axiomsClean typed

private theorem declared :
    (ExactPortBounds.capacities io).map Prod.fst = io.buffers := by
  decide +kernel

private theorem distinct : io.buffers.Nodup := by
  decide +kernel

private theorem flat (channel : IOChannel) (member : channel ∈ ExactPortBounds.channels io) :
    channel.shape.length = 1 := by
  have checked : (ExactPortBounds.channels io).all (fun p => decide (p.shape.length = 1)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked channel member)

theorem bounded : io.InBounds bounds inputs :=
  ExactPortBounds.linear io inputs declared distinct flat (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

#axiomsClean declared
#axiomsClean distinct
#axiomsClean flat
#axiomsClean admitted
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.WitnessInput
