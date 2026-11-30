import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryDotWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

def queryUpstream (i : Nat) : FP.Value .bf16 := if i=2560 then one16 else zero16

def queryWitnessState : State Carrier :=
  {witnessState with mem := fun r i =>
    if r="input3" then Cell.mk .bf16 (value16 (queryUpstream i)) else witnessState.mem r i}

theorem query_witness_inputs : ForwardInputs queryWitnessState :=
  ⟨witness_inputs.query,witness_inputs.key,witness_inputs.value⟩

theorem query_witness_grad (i : Nat) :
    (queryWitnessState.mem "input3" i).read .bf16=value16 (queryUpstream i) := rfl

#axiomsClean query_witness_inputs
#axiomsClean query_witness_grad
end
end VeriTile.Triton.FP.BaddbmmMask
