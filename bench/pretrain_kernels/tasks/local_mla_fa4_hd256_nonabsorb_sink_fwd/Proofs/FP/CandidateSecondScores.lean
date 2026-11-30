import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateFirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.FirstSinkAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSecondHeadWidening64
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSecondHeadWidening65
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate66ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SecondMaskScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateSecondScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (WideFirstHeadRows newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput (runOutputCandidate63)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkSecondHeadWidening
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores (runScoreCandidate66)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open RotaryExecution (one_write)
open RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)
open SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24500000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem at_source {M : Algebra Word} {code source : List ComputeStmt} {s t : State Word}
    (ran : Trace M bounds code s t) (same : code = source) : Trace M bounds source s t :=
  same ▸ ran

private theorem preserve_heads {s t : State Word} {writes : List (RegionName × Nat)} {r : RegionName}
    {words : Fin 256 → Cell Word}
    (frames : Frames writes s t) (outside : ∀ q ∈ writes, r ≠ q.1)
    (known : WideFirstHeadRows s r 8 words) : WideFirstHeadRows t r 8 words := by
  intro g j
  exact (frames r _ (fun q h => Or.inl (outside q h))).trans (known g j)

attribute [local irreducible] runCandidate64 in
private theorem query_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_2" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthCandidate64 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_26" rows (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_26",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate64 primitive rows s
  have executed : Trace (SinkPreparation.model rest) bounds (widthCandidate64 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate64 primitive rows s bounds
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_26",rows)] s next.val :=
    one_write (frameCandidate64 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_26" rows
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) :=
    stageWordsCandidate64 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩

attribute [local irreducible] runCandidate65 in
private theorem key_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_3" 524288
      (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (widthCandidate65 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_27" rows (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_27",rows)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate65 primitive rows s
  have executed : Trace (SinkPreparation.model rest) bounds (widthCandidate65 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate65 primitive rows s bounds
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_27",rows)] s next.val :=
    one_write (frameCandidate65 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_27" rows
      (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) :=
    stageWordsCandidate65 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩

private theorem widen (rest : Algebra Word) (s : State Word)
    (q : MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (k : MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 350).take 10) s t ∧
      MemoryAs t "candidate_vto_copy_26" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_27" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_26",262144),("candidate_vto_copy_27",262144)] s t := by
  obtain ⟨query,ranQuery,queryWords,queryFrame⟩ := query_widening rest s 262144 (Nat.le_refl _) q
  obtain ⟨key,ranKey,keyWords,keyFrame⟩ := key_widening rest query 262144 (Nat.le_refl _)
    (retain_words queryFrame (by decide) k)
  have blocks : ((Kernels.candidate.surfaceBody.drop 350).take 5) ++
      ((Kernels.candidate.surfaceBody.drop 355).take 5) =
      ((Kernels.candidate.surfaceBody.drop 350).take 10) := rfl
  refine ⟨key, at_source ((at_source ranQuery widthCandidate64_exact).concat
    (at_source ranKey widthCandidate65_exact)) blocks, ?_, keyWords, queryFrame.append keyFrame⟩
  exact retain_words keyFrame (by decide) queryWords

theorem ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 386) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) := by
  obtain ⟨scores,prefixTrace,view,values,q,k,masked⟩ := CandidateFirstScores.ready rest s input
  have sinks : MemoryAs scores "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16) :=
    view.sinkLogits
  obtain ⟨prob,ranProb,weights,fsProb⟩ := SinkAttention.First.execute rest scores masked sinks
  have readyValues := retain_words fsProb (by decide +kernel) values
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨product,ranProduct,fsProduct,first⟩ := runOutputCandidate63 primitive bounds prob weights
    readyValues (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have probFrames : Frames (SinkAttention.First.writes ++ ([("candidate_vbmm_3",262144)] : List (RegionName × Nat))) scores product :=
    fsProb.append (one_write fsProduct)
  obtain ⟨wide,ranWide,left,right,fsWide⟩ := widen rest product
    (retain_words probFrames (by decide +kernel) q) (retain_words probFrames (by decide +kernel) k)
  obtain ⟨dot,ranDot,fsDot,dots⟩ := runScoreCandidate66 primitive bounds wide left right
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t,ranMask,maskedAgain,fsMask⟩ := CandidateScores.SecondMask.execute rest dot dots
  have tailFrames := fsWide.append ((one_write fsDot).append fsMask)
  have allFrames := probFrames.append tailFrames
  have prefixBlocks :
      Kernels.candidate.surfaceBody.take 320 ++
        (((Kernels.candidate.surfaceBody.drop 320).take 26) ++
          (((Kernels.candidate.surfaceBody.drop 346).take 4) ++
            (((Kernels.candidate.surfaceBody.drop 350).take 10) ++
              (((Kernels.candidate.surfaceBody.drop 360).take 4) ++
                ((Kernels.candidate.surfaceBody.drop 364).take 22))))) =
      Kernels.candidate.surfaceBody.take 386 := rfl
  refine ⟨t,?_,?_,?_,?_,maskedAgain⟩
  · exact at_source (prefixTrace.concat (ranProb.concat (ranProduct.concat
      (ranWide.concat (ranDot.concat ranMask))))) prefixBlocks
  · exact prepared_after_writes view allFrames (by decide +kernel)
  · exact retain_words allFrames (by decide +kernel) values
  · exact preserve_heads tailFrames (by decide +kernel) first

#axiomsClean ready
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateSecondScores
