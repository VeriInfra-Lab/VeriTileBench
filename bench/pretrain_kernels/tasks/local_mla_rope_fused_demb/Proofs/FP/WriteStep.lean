import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.PrefixFrame
namespace VeriTile.Triton.FP.MLARotary
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section

structure WriteStep (M : Algebra Word) (b : RegionName → Nat) (code : List ComputeStmt)
    (r : RegionName) (n : Nat) (before after : State Word) : Prop where
  trace : Trace M b code before after
  frame : ∀ q i, q ≠ r ∨ n ≤ i → after.mem q i = before.mem q i

theorem resultOfRun {M : Algebra Word} {b : RegionName → Nat} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {s x y : State Word}
    (step : WriteStep M b code r n s x) (executed : run M code s=some y) : x=y :=
  Option.some.inj (step.trace.ran.symm.trans executed)

#axiomsClean resultOfRun
end
end VeriTile.Triton.FP.MLARotary
