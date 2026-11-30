import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

theorem step_keeps_region {rest : Algebra Word} (step : Stage rest)
    (before after : State Word) (link : after = step.finish before)
    (region : RegionName) (offset : Nat) (other : region ≠ step.write.1) :
    after.mem region offset = before.mem region offset := by
  subst after
  apply step.frame before region offset
  intro pair included
  simp only [List.mem_singleton] at included
  subst pair
  exact Or.inl other

#axiomsClean step_keeps_region

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
