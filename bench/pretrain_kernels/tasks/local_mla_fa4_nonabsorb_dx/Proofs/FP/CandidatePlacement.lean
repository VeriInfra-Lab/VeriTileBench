import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateLaterQueryAdjointWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.LaterPlacementSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateGradients

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidatePlacement

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine profile)
open LaterPlacementSource

noncomputable section
set_option maxRecDepth 31500
set_option maxHeartbeats 21000000
attribute [local irreducible] relabel

def Key (s : State Word) :=
  MemoryAs s "candidate_vto_copy_24" 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))

theorem exact_head {s : State Word} {r : RegionName} {n : Nat}
    (read : MemoryAs s r n (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))) :
    local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack.Head32 s r n Bool.false := by
  intro i hi
  by_cases first : i % 192 = 0
  · rw [if_pos first]
    have h := read i hi
    dsimp only at h
    rw [decide_eq_true first] at h
    exact h
  · rw [if_neg first]
    have h := read i hi
    dsimp only at h
    rw [decide_eq_false first] at h
    exact ⟨Bool.false, h.trans (congrArg fp (by decide +kernel))⟩

structure Placed (s : State Word) : Prop where
  values : Zero16 s "candidate_vslice_backward" 262144
  keys : Zero16 s "candidate_vslice_backward_1" 393216
  queries : Zero16 s "candidate_vslice_backward_2" 393216

theorem execute (rest : Algebra Word) (s : State Word)
    (values : Zero16 s "candidate_vbmm_6" 131072)
    (keys : Zero32 s "candidate_vbmm_8" 196608)
    (weights : Key s)
    (derivative : Zero32 s "candidate_vmul_21" 131072) :
    ∃ t, Trace (machine rest) limits (slice targetBody 423 29) s t ∧ Placed t := by
  let M := profile rest
  let seed := relabel names.symm s
  obtain ⟨a, ra, query⟩ := CandidateLaterQueryAdjoint.execute_zero M seed
    (source_memory (names := names) (by decide +kernel) derivative)
    (exact_head (source_memory (names := names) (source := "candidate_vto_copy_32") (by decide +kernel) weights))
  obtain ⟨b, rb, v⟩ := CandidateDense.Stage472.execute_zero M a
    (keep ra (by decide +kernel) (source_memory (names := names) (by decide +kernel) values))
  obtain ⟨c, rc, k⟩ := CandidateDense.Stage477.execute_zero M b
    (keep (ra.concat rb) (by decide +kernel) (source_memory (names := names) (by decide +kernel) keys))
  obtain ⟨d, rd, k'⟩ := CandidateDense.Stage482.execute_zero M c k
  obtain ⟨e, re, q⟩ := CandidateDense.Stage487.execute_zero M d
    (keep (rb.concat (rc.concat rd)) (by decide +kernel) query)
  obtain ⟨t, rt, q'⟩ := CandidateDense.Stage492.execute_zero M e q
  have at477 := next 468 4 5 ra rb
  have at482 := next 468 9 5 at477 rc
  have at487 := next 468 14 5 at482 rd
  have at492 := next 468 19 5 at487 re
  have old := next 468 24 5 at492 rt
  have moved := Block.transport (machine rest) s t old
  exact ⟨relabel names t, moved,
    ⟨target_memory (names := names) (by decide +kernel)
        (keep (rc.concat (rd.concat (re.concat rt))) (by decide +kernel) v),
     target_memory (names := names) (by decide +kernel) (keep (re.concat rt) (by decide +kernel) k'),
     target_memory (names := names) (by decide +kernel) q'⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidatePlacement
