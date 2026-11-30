import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkLateQuery.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkEarlyQuery.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkPlaceQuery.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateLaterQueryAdjointWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidatePlacement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateQuery

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine profile)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_nonabsorb_dx.CandidatePlacement (exact_head)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 16500000
attribute [local irreducible] relabel

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (offset width : Nat) := (body.drop offset).take width

def Keys (s : State Word) (port : RegionName) : Prop :=
  MemoryAs s port 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))

theorem later (rest : Algebra Word) (s : State Word) (gradient : Zero32 s "candidate_vmul_22" 131072)
    (keys : Keys s "candidate_vto_copy_27") :
    ∃ t, Trace (machine rest) caps (slice 458 4) s t ∧ Zero32 t "candidate_vbmm_9" 196608 := by
  let names := CandidateSinkLateQuery.names
  obtain ⟨t, trace, value⟩ := CandidateLaterQueryAdjoint.execute_zero (profile rest) (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) gradient)
    (exact_head (source_memory (names := names) (by decide +kernel) keys))
  exact ⟨relabel names t, CandidateSinkLateQuery.Block.transport (machine rest) s t trace,
    target_memory (names := names) (by decide +kernel) value⟩

theorem place (rest : Algebra Word) (s : State Word) (gradient : Zero32 s "candidate_vbmm_9" 196608) :
    ∃ t, Trace (machine rest) caps (slice 477 10) s t ∧ Zero16 t "candidate_vslice_backward_3" 393216 := by
  let names := CandidateSinkPlaceQuery.names
  obtain ⟨a, ra, narrowed⟩ := CandidateDense.Stage487.execute_zero (profile rest) (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) gradient)
  obtain ⟨t, rt, placed⟩ := CandidateDense.Stage492.execute_zero (profile rest) a narrowed
  have source := next 487 5 5 ra rt
  exact ⟨relabel names t, CandidateSinkPlaceQuery.Block.transport (machine rest) s t source,
    target_memory (names := names) (by decide +kernel) placed⟩

theorem earlier (rest : Algebra Word) (s : State Word) (gradient : Zero32 s "candidate_vmul_23" 131072)
    (keys : Keys s "candidate_vto_copy_23") :
    ∃ t, Trace (machine rest) caps (slice 529 4) s t ∧ Zero32 t "candidate_vbmm_13" 196608 := by
  let names := CandidateSinkEarlyQuery.names
  obtain ⟨t, trace, value⟩ := CandidateLaterQueryAdjoint.execute_zero (profile rest) (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) gradient)
    (exact_head (source_memory (names := names) (by decide +kernel) keys))
  exact ⟨relabel names t, CandidateSinkEarlyQuery.Block.transport (machine rest) s t trace,
    target_memory (names := names) (by decide +kernel) value⟩

#axiomsClean later
#axiomsClean place
#axiomsClean earlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateQuery
