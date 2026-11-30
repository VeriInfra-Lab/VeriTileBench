import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryGradientWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

/-- Both gradient kernels use these scratch capacities. The output has the
larger query-gradient capacity; all logical IO addresses stay within it. -/
def regularGradBounds (r : RegionName) : Nat :=
  if r ∈ (["vtriu", "candidate_vtriu"] : List RegionName) then 16384
  else if r ∈ (["vmasked_fill"] : List RegionName) then 32768
  else if r ∈ (["input1", "input2", "vsum_1", "candidate_vsum_1"] : List RegionName) then 262144
  else if r ∈ (["input0", "input3", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "vbmm_3", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_1", "candidate_vto_copy_2", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vto_copy_3", "candidate_vbmm_2", "candidate_vmul", "out"] : List RegionName) then 524288
  else 0

def regularGradInput (q i : Nat) : FP.Value .bf16 :=
  if i=q*2048 then one16 else zero16

def regularGradState (q : Nat) : State Carrier :=
  {witnessState with mem := fun r i =>
    if r="input3" then Cell.mk .bf16 (value16 (regularGradInput q i)) else witnessState.mem r i}

theorem regular_grad_inputs (q : Nat) : ForwardInputs (regularGradState q) :=
  ⟨witness_inputs.query,witness_inputs.key,witness_inputs.value⟩

theorem regular_grad_input (q i : Nat) :
    ((regularGradState q).mem "input3" i).read .bf16=value16 (regularGradInput q i) := rfl

namespace RegularGradient

def keyColumn (q : Fin 128) : FP.Value .bf16 :=
  FP.mul .ieeeValue
    (FP.cast .bf16 .ieeeValue (if q.val=1 then KeyGradient.quarter else zero32))
    (FP.cast .bf16 .ieeeValue (scaleWord Bool.false))

def queryRow (k : Fin 128) : FP.Value .bf16 :=
  FP.mul .ieeeValue
    (FP.cast .bf16 .ieeeValue (QueryGradient.scoreGradWord Bool.false 5 k))
    (FP.cast .bf16 .ieeeValue (scaleWord Bool.false))

def keyDotWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x40350000
def queryDotWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3a800000

theorem key_dot : wordDot 128 (fun _=>qUniform) keyColumn=keyDotWord := by decide +kernel
theorem query_dot : wordDot 128 queryRow (fun _=>kUniform)=queryDotWord := by decide +kernel

theorem inactive_softmax_gradient (candidate : Bool) (q k : Fin 128) :
    FP.mul .ieeeValue (FP.sub .ieeeValue zero32 zero32) (KeyGradient.probability32 candidate q k)=zero32 := by
  rw [show FP.sub .ieeeValue zero32 zero32=zero32 by decide +kernel]
  exact KeyGradient.zero_gradient candidate q k

#axiomsClean key_dot
#axiomsClean query_dot
#axiomsClean inactive_softmax_gradient
end RegularGradient

#axiomsClean regular_grad_inputs
#axiomsClean regular_grad_input
end
end VeriTile.Triton.FP.BaddbmmMask
