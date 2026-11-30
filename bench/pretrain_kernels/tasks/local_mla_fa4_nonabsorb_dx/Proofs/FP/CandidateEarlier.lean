import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidatePlacement
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateReversePass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateSecondSource.Reverse
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.EarlierQuerySource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateLaterQueryAdjointWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateEarlier

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_wgrad.CandidateForward (Probability)
open local_mla_fa4_nonabsorb_wgrad.CandidateProbabilityWords (narrowed)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine profile configured)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (candidateDonor candidate_donor)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19500000
attribute [local irreducible] relabel

structure Before (s : State Word) : Prop where
  probability : Probability s "candidate_vsoftmax"
  weights : MemoryAs s "candidate_vto_copy_22" 131072 narrowed
  query : MemoryAs s "candidate_vto_copy_20" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vto_copy_21" 196608
    (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))
  values : Zero16 s "candidate_vbmm_1" 262144
  upstream : Zero16 s "candidate_vmm_4" 262144

structure Result (s : State Word) : Prop where
  values : Zero16 s "candidate_vbmm_10" 131072
  keys : Zero32 s "candidate_vbmm_12" 196608
  query : Zero32 s "candidate_vbmm_13" 196608

theorem execute (rest : Algebra Word) (s : State Word) (input : Before s) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      (EarlierQuerySource.slice EarlierQuerySource.targetBody 452 41) s t ∧ Result t := by
  let middle := CandidateSecondSource.names
  let after := EarlierQuerySource.names
  let seed := candidateDonor (configured rest)
  have backendAt := candidate_donor (configured rest)
  obtain ⟨a, ra, values, keys, gradient⟩ := CandidateReversePass.execute seed .earlier (relabel middle.symm s)
    (source_memory (names := middle) (by decide +kernel) input.weights)
    (source_memory (names := middle) (by decide +kernel) input.probability)
    (source_memory (names := middle) (by decide +kernel) input.query)
    (source_memory (names := middle) (by decide +kernel) input.values)
    (source_memory (names := middle) (by decide +kernel) input.upstream)
  rw [backendAt] at ra
  let b := relabel middle a
  have reverse := CandidateSecondSource.Reverse.transport (machine rest) s a ra
  have dProb : Zero32 b "candidate_vmul_22" 131072 :=
    target_memory (names := middle) (by decide +kernel) gradient
  obtain ⟨t, rt, observed⟩ :=
    local_mla_fa4_te_rope_nonabsorb_dx.CandidateLaterQueryAdjoint.execute_zero
      (profile rest) (relabel after.symm b)
      (source_memory (names := after) (by decide +kernel) dProb)
      (CandidatePlacement.exact_head (source_memory (names := after) (source := "candidate_vto_copy_32")
        (by decide +kernel) (keep reverse (by decide +kernel) input.key)))
  have query := EarlierQuerySource.Block.transport (machine rest) b t rt
  exact ⟨relabel after t, next 452 37 4 reverse query,
    ⟨keep query (by decide +kernel) (target_memory (names := middle) (by decide +kernel) values),
     keep query (by decide +kernel) (target_memory (names := middle) (by decide +kernel) keys),
     target_memory (names := after) (by decide +kernel) observed⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateEarlier
