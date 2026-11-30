import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.FirstRow
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 zero16 one16)
noncomputable section

/-- One nonzero value in the destination column distinguishes the two softmax rows. -/
def valueInput (i : Nat) : FP.Value .bf16 :=
  if i=0 then one16 else zero16

def resultWord (candidate : Bool) : FP.Value .bf16 :=
  if candidate then zero16 else one16

structure ForwardInputs (s : State Carrier) : Prop where
  query : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform
  key : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform
  value : ∀ i, (s.mem "input2" i).read .bf16=value16 (valueInput i)

def forwardBounds (mla : Bool) (r : RegionName) : Nat :=
  let rows := if mla then 131072 else 524288
  if r="input0" then if mla then 196608 else 524288
  else if r="input1" then if mla then 196608 else 262144
  else if r="input2" then if mla then 131072 else 262144
  else if r="vtriu" ∨ r="candidate_vtriu" then 16384
  else if r="vmasked_fill" then 32768
  else if r ∈ (["out", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vto_copy_1", "vbmm_1",
      "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vmasked_fill", "candidate_vsoftmax",
      "candidate_vto_copy_1", "candidate_vbmm"] : List RegionName) then rows
  else 0

theorem read_cell {d : TileDType} {c : Cell Carrier} {v : FP.Structural.Value Carrier d}
    (h : c=Cell.mk d v) : c.read d=v := by
  subst c
  simp [Cell.read]

end
end VeriTile.Triton.FP.BaddbmmMask
