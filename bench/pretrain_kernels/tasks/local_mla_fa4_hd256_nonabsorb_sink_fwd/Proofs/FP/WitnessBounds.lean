import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.HD256NonAbsorbScore (linear_cell)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 18000000

abbrev io := IO.FP.io Word

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun c => (c.buf, c.shape.headD 0)

/-- Use the capacities of the checked-in IO channels for the fixed input. -/
def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_cell]
  exact j.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun p => decide (p.shape = [bounds p.buf])) = Bool.true := by decide +kernel

theorem bounded : io.InBounds bounds inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r missing
    simp only [bounds, if_neg missing]
  · intro i j _
    fin_cases i
    all_goals exact bounded_channel _ (by decide +kernel) j
  · intro o j _
    fin_cases o
    exact bounded_channel _ (by decide +kernel) j
  · intro k j _
    let channel := io.scratch[k]
    have present : channel ∈ io.scratch := List.getElem_mem k.isLt
    have shaped : channel.shape = [bounds channel.buf] :=
      of_decide_eq_true (List.all_eq_true.mp scratch_shapes channel present)
    exact bounded_channel channel shaped j

#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput
