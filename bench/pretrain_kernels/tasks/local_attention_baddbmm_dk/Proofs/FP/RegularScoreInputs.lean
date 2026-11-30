import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradNumerics

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

structure RegularScoreInputs (s : State Carrier) : Prop where
  query : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform
  key : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform

def uniformGradState (q : Nat) : State Carrier :=
  {regularGradState q with mem := fun r i=>
    if r="input2" then Cell.mk .bf16 (value16 one16) else (regularGradState q).mem r i}

theorem uniform_score_inputs (q : Nat) : RegularScoreInputs (uniformGradState q) :=
  ⟨(regular_grad_inputs q).query,(regular_grad_inputs q).key⟩

theorem uniform_grad_input (q i : Nat) :
    ((uniformGradState q).mem "input3" i).read .bf16=value16 (regularGradInput q i) :=
  regular_grad_input q i

theorem uniform_value_input (q i : Nat) :
    ((uniformGradState q).mem "input2" i).read .bf16=value16 one16 := rfl

#axiomsClean uniform_score_inputs
#axiomsClean uniform_grad_input
#axiomsClean uniform_value_input
end
end VeriTile.Triton.FP.BaddbmmMask
