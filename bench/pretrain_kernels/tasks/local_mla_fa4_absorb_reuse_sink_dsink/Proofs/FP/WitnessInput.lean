import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000

abbrev bounds := ReferenceTransport.bounds
abbrev io := IO.FP.io Word

abbrev sample := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.sample

def inputs : io.Inputs := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.inputs

theorem typed : io.InputCells inputs sample := by
  intro i j present
  exact VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.typed i j present

theorem admitted : IO.FP.admissible inputs := trivial

private theorem declared :
    (ExactPortBounds.capacities io).map Prod.fst = io.buffers := by decide +kernel

private theorem distinct : io.buffers.Nodup := by decide +kernel

private theorem flat (c : IOChannel) (member : c ∈ ExactPortBounds.channels io) :
    c.shape.length = 1 := by
  have checked : (ExactPortBounds.channels io).all (fun p => decide (p.shape.length = 1)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked c member)

theorem bounded : io.InBounds bounds inputs :=
  ExactPortBounds.linear io inputs declared distinct flat (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

#axiomsClean typed
#axiomsClean admitted
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.WitnessInput
