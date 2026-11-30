import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.WitnessInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17500000

abbrev sample := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.sample
abbrev io := IO.FP.io Word

def inputs : io.Inputs := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.inputs

theorem admitted : IO.FP.admissible inputs := trivial

theorem typed : io.InputCells inputs sample :=
  local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.typed

theorem sink : MemoryAs sample "parameter7" 8 (fun _ => fp negativeInfinity) :=
  local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.sink

theorem gradient : MemoryAs sample "input1" 131072 (fun _ => bf plus16) :=
  local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.gradient

abbrev bounds := ExactPortBounds.bounds io

private theorem declared : (ExactPortBounds.capacities io).map Prod.fst = io.buffers := by
  decide +kernel

private theorem distinct : io.buffers.Nodup := by decide +kernel

private theorem flat (c : IOChannel) (member : c ∈ ExactPortBounds.channels io) : c.shape.length = 1 := by
  have checked : (ExactPortBounds.channels io).all (fun p => decide (p.shape.length = 1)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked c member)

theorem bounded : io.InBounds bounds inputs :=
  ExactPortBounds.linear io inputs declared distinct flat
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

#axiomsClean admitted
#axiomsClean typed
#axiomsClean sink
#axiomsClean gradient
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.WitnessInput
