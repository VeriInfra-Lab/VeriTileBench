import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.Bounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 350000
attribute [local irreducible] Transfers relabel Kernels.original Kernels.candidate

private theorem transport_part (M : Algebra Word) (n : Renaming) (cap : RegionName → Nat)
    {old new : List ComputeStmt} {s t : State Word}
    (bound : Transfers M cap (sourceBounds n cap) old)
    (mapping : ProgramCorrespondence n old new)
    (ran : Trace M cap old (relabel n.symm s) t) : Trace M cap new s (relabel n t) :=
  mapping.transfer_trace M cap s t ran.ran
    (trace M cap (sourceBounds n cap) old bound _ ran.safe)

private theorem transport_two (M : Algebra Word) (n : Renaming) (cap : RegionName → Nat)
    {oldHead oldTail newHead newTail : List ComputeStmt} {s c t : State Word}
    (headBounds : Transfers M cap (sourceBounds n cap) oldHead)
    (tailBounds : Transfers M cap (sourceBounds n cap) oldTail)
    (headMapping : ProgramCorrespondence n oldHead newHead)
    (tailMapping : ProgramCorrespondence n oldTail newTail)
    (first : Trace M cap oldHead (relabel n.symm s) c)
    (last : Trace M cap oldTail c t) :
    Trace M cap (newHead ++ newTail) s (relabel n t) := by
  have before := transport_part M n cap headBounds headMapping first
  have undo : n.symm.symm = n := by
    cases n
    simp only [Renaming.symm, Equiv.symm_symm]
  have inverse : relabel n.symm (relabel n c) = c := by
    have h := relabel_inverse n.symm c
    rw [undo] at h
    exact h
  have former : Trace M cap oldTail (relabel n.symm (relabel n c)) t := inverse.symm ▸ last
  have after := transport_part M n cap tailBounds tailMapping former
  exact before.concat after

theorem transport (M : Algebra Word) (s c t : State Word)
    (first : Trace M limits (reference.take 85) (relabel names.symm s) c)
    (last : Trace M limits (slice reference 94 5) c t) :
    Trace M limits (target.take 90) s (relabel names t) :=
  pin (transport_two M names limits (bounded M) (capacity4 M) binding source4 first last) prefix_target

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
