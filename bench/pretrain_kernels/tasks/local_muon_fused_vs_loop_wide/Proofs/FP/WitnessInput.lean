import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop_wide.IO
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.UniformWords
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_muon_fused_vs_loop_wide.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.MuonFusedUniform (gradient zero16)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

abbrev io := IO.FP.io Word

def cells (r : RegionName) (_i : Nat) : Cell Word :=
  Cell.mk .bf16 (store16 (if r = "input0" then gradient else zero16))

def sample : State Word :=
  { VeriTile.Triton.FP.PermutePair.sample with mem := cells }

def inputs : io.Inputs :=
  Fin.cases (fun _ => store16 zero16)
    (Fin.cases (fun _ => store16 gradient) (fun i => Fin.elim0 i))

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample := by
  intro i j _
  fin_cases i <;> rfl

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun c => (c.buf, c.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

private theorem bounded_channel (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using j.1.isLt

private theorem scratch_shapes :
    io.scratch.all (fun c => decide (c.shape = [bounds c.buf])) = Bool.true := by
  decide +kernel

theorem bounded : io.InBounds bounds inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r missing
    exact if_neg missing
  · intro i j _
    fin_cases i
    all_goals exact bounded_channel _ (by decide +kernel) j
  · intro o j _
    fin_cases o
    exact bounded_channel _ (by decide +kernel) j
  · intro k j _
    let c := io.scratch[k]
    have member : c ∈ io.scratch := List.getElem_mem k.isLt
    have shape := of_decide_eq_true (List.all_eq_true.mp scratch_shapes c member)
    exact bounded_channel c shape j

#axiomsClean typed
#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_muon_fused_vs_loop_wide.WitnessInput
