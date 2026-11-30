import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparsePrefixReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

/-- A readback from a shorter execution remains available after a write-free suffix. -/
theorem carry {M : Algebra Word} {limits : RegionName → Nat} {s a t : State Word}
    {body : List ComputeStmt} {start count : Nat}
    (front : Trace M limits (body.take start) s a)
    (whole : Trace M limits (body.take (start + count)) s t)
    (r : RegionName) (frame : ((body.drop start).take count).all (avoids r) = Bool.true)
    {n : Nat} {words : Nat → Cell Word} (data : MemoryAs a r n words) : MemoryAs t r n words := by
  have suffix := whole.ran
  rw [List.take_add, run_append, front.ran] at suffix
  exact fun i hi => (preserved M r i _ frame a t suffix).trans (data i hi)

#axiomsClean carry
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparsePrefixReadback
