import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WideConcatenatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.ConcatenatedHeads

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.WideConcatenatedHeads

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32 witnessRest one16)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open RotaryExecution (one_write)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)
open VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateHeadConcatenation

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000

private theorem at_source {M : Algebra Word} {caps : RegionName → Nat}
    {code source : List ComputeStmt} {s t : State Word}
    (verified : Trace M caps code s t) (exactName : code = source) :
    Trace M caps source s t :=
  exactName ▸ verified

attribute [local irreducible] runCandidate53 in
private theorem query_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_2" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthCandidate53 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_22" rows (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_22",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate53 primitive rows s
  have executed : Trace (SinkPreparation.model rest) bounds (widthCandidate53 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate53 primitive rows s bounds
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_22",rows)] s next.val :=
    one_write (frameCandidate53 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_22" rows
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) :=
    stageWordsCandidate53 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩

attribute [local irreducible] runCandidate54 in
private theorem key_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_3" 524288
      (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthCandidate54 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_23",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate54 primitive rows s
  have executed : Trace (SinkPreparation.model rest) bounds (widthCandidate54 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate54 primitive rows s bounds
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_23",rows)] s next.val :=
    one_write (frameCandidate54 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_23" rows
      (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) :=
    stageWordsCandidate54 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩

theorem ready (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 204) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_22" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_23" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
  obtain ⟨heads,prefixTrace,view,values,q,k,norm⟩ := PreparedContinuation.ConcatenatedHeads.candidate_ready rest s input
  obtain ⟨query,ranQuery,queryWords,queryFrame⟩ := query_widening rest heads 262144 (Nat.le_refl _) q
  obtain ⟨key,ranKey,keyWords,keyFrame⟩ := key_widening rest query 262144 (Nat.le_refl _)
    (retain_words queryFrame (by decide) k)
  have frames := queryFrame.append keyFrame
  have pieces : ((Kernels.candidate.surfaceBody.drop 90).take 194) ++
      (((Kernels.candidate.surfaceBody.drop 284).take 5) ++
        ((Kernels.candidate.surfaceBody.drop 289).take 5)) = ((Kernels.candidate.surfaceBody.drop 90).take 204) := rfl
  have ran : Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 204) s key :=
    at_source (prefixTrace.concat ((at_source ranQuery widthCandidate53_exact).concat
      (at_source ranKey widthCandidate54_exact))) pieces
  refine ⟨key,ran,?_,?_,?_,?_,?_,keyWords,?_⟩
  · exact prepared_after_writes view frames (by decide +kernel)
  · exact retain_words frames (by decide) values
  · exact retain_words frames (by decide) q
  · exact retain_words frames (by decide) k
  · exact retain_words keyFrame (by decide) queryWords

  · exact retain_words frames (by decide) norm

#axiomsClean ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.WideConcatenatedHeads
