import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

def WideFirstHeadRows (s : State Word) (r : RegionName) (groups : Nat)
    (values : Fin 256 → Cell Word) : Prop :=
  ∀ (g : Fin groups) (lane : Fin 256), s.mem r (g.val * 32768 + lane.val) = values lane

theorem wide_heads_preserve {s t : State Word} {written kept : RegionName} {limit groups : Nat}
    {values : Fin 256 → Cell Word}
    (frame : ∀ (r : RegionName) (i : Nat), r ≠ written ∨ limit ≤ i → t.mem r i = s.mem r i)
    (different : kept ≠ written) (reads : WideFirstHeadRows s kept groups values) :
    WideFirstHeadRows t kept groups values := by
  intro g lane
  exact (frame kept _ (Or.inl different)).trans (reads g lane)

end VeriTile.Triton.FP.HD256NonAbsorbScore
