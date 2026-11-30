import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.WitnessState
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyGradientWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

def keyBounds (r : RegionName) : Nat :=
  if r ∈ (["vtriu", "candidate_vtriu"] : List RegionName) then 16384
  else if r ∈ (["vmasked_fill"] : List RegionName) then 32768
  else if r ∈ (["input2", "input3", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_1", "candidate_vto_copy_2", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vto_copy_3"] : List RegionName) then 131072
  else if r ∈ (["input0", "input1", "vbmm_3", "candidate_vbmm_2", "candidate_vmul", "out"] : List RegionName) then 196608
  else 0

def KeyInputRegion (r : RegionName) : Prop :=
  r ∈ (["input0","input1","input2","input3"] : List RegionName)

instance (r : RegionName) : Decidable (KeyInputRegion r) :=
  inferInstanceAs (Decidable (r ∈ (["input0","input1","input2","input3"] : List RegionName)))

def KeyInputFrame (s t : State Carrier) : Prop :=
  ∀ r, KeyInputRegion r → ∀ i, t.mem r i=s.mem r i

theorem key_input_ne {r target : RegionName} (inInput : KeyInputRegion r)
    (scratch : ¬ KeyInputRegion target) : r ≠ target := by
  intro eq
  exact scratch (eq ▸ inInput)

theorem KeyInputFrame.trans {a b c : State Carrier} (h : KeyInputFrame a b)
    (g : KeyInputFrame b c) : KeyInputFrame a c :=
  fun r input i => (g r input i).trans (h r input i)

def upstreamInput (i : Nat) : FP.Value .bf16 := if i=512 then one16 else zero16

def keyWitnessState : State Carrier :=
  {witnessState with mem := fun r i=>
    if r="input3" then Cell.mk .bf16 (value16 (upstreamInput i)) else witnessState.mem r i}

theorem key_witness_inputs : ForwardInputs keyWitnessState := by
  constructor
  · exact witness_inputs.query
  · exact witness_inputs.key
  · exact witness_inputs.value

theorem key_witness_grad (i : Nat) :
    (keyWitnessState.mem "input3" i).read .bf16=value16 (upstreamInput i) := rfl

#axiomsClean key_witness_inputs
#axiomsClean key_witness_grad
end
end VeriTile.Triton.FP.BaddbmmMask
