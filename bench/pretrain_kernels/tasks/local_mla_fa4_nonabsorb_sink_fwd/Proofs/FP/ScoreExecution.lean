import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateScorePrefixes

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ScoreSource

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

theorem scoreHeads (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ sourceBounds scoreHeadsNames limits r)
    (mem_candidate_vcat : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (mem_candidate_vcat_1 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.candidate.surfaceBody.drop 266).take 28) s t ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_22" 196608 (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_23" 196608 (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) ∧
      (∀ (r : RegionName) (i : Nat), r ∉ candidateScoreHeadsWrites.map scoreHeadsNames.regions → t.mem r i = s.mem r i) := by
  let seed := relabel scoreHeadsNames.symm s
  obtain ⟨u, ran, words0, words1, words2, words3, words4, frame⟩ :=
    candidateScoreHeads rest (sourceBounds scoreHeadsNames limits) fit seed mem_candidate_vcat mem_candidate_vcat_1 mem_candidate_vmm_1 mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6
  have execution := scoreHeads_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel scoreHeadsNames u, ⟨execution.1,execution.2⟩, words0, words1, words2, words3, words4, relabel_frame frame⟩

#axiomsClean scoreHeads


theorem firstScore (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ sourceBounds firstScoreNames limits r)
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_22" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_23" 196608 (fun a=>fp (headLane32 Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.candidate.surfaceBody.drop 294).take 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)) ∧
      (∀ (r : RegionName) (i : Nat), r ∉ candidateFirstScoreWrites.map firstScoreNames.regions → t.mem r i = s.mem r i) := by
  let seed := relabel firstScoreNames.symm s
  obtain ⟨u, ran, words0, frame⟩ :=
    candidateFirstScore rest (sourceBounds firstScoreNames limits) fit seed mem_candidate_vto_copy_20 mem_candidate_vto_copy_21
  have execution := firstScore_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel firstScoreNames u, ⟨execution.1,execution.2⟩, words0, relabel_frame frame⟩

#axiomsClean firstScore


theorem secondHeadDot (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ sourceBounds secondHeadDotNames limits r)
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.candidate.surfaceBody.drop 350).take 14) s t ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) ∧
      (∀ (r : RegionName) (i : Nat), r ∉ candidateSecondHeadDotWrites.map secondHeadDotNames.regions → t.mem r i = s.mem r i) := by
  let seed := relabel secondHeadDotNames.symm s
  obtain ⟨u, ran, words0, frame⟩ :=
    candidateSecondHeadDot rest (sourceBounds secondHeadDotNames limits) fit seed mem_candidate_vcat_2 mem_candidate_vcat_3
  have execution := secondHeadDot_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel secondHeadDotNames u, ⟨execution.1,execution.2⟩, words0, relabel_frame frame⟩

#axiomsClean secondHeadDot


theorem secondScore (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ sourceBounds secondScoreNames limits r)
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) limits ((Kernels.candidate.surfaceBody.drop 364).take 22) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧
      (∀ (r : RegionName) (i : Nat), r ∉ candidateSecondScoreWrites.map secondScoreNames.regions → t.mem r i = s.mem r i) := by
  let seed := relabel secondScoreNames.symm s
  obtain ⟨u, ran, words0, frame⟩ :=
    candidateSecondScore rest (sourceBounds secondScoreNames limits) fit seed mem_candidate_vbmm_4
  have execution := secondScore_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel secondScoreNames u, ⟨execution.1,execution.2⟩, words0, relabel_frame frame⟩

#axiomsClean secondScore

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution
