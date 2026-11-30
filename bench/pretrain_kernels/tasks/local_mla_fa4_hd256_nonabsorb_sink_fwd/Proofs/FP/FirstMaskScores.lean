import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate59ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate60ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.FirstMask

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp signed predicate causalOff scoreWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest scaledHDScore newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open RotaryExecution (one_write)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16500000

private theorem at_source {M : Algebra Word} {a source : List ComputeStmt} {s t : State Word}
    (run : Trace M bounds a s t) (exactCode : a = source) : Trace M bounds source s t :=
  exactCode ▸ run

private theorem package {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (r : RegionName) (n : Nat) (word : Nat → Cell Word)
    (trace : Trace M bounds code s t) (readback : MemoryAs t r n word)
    (frame : Frames [(r,n)] s t) :
    ∃ t, Trace M bounds code s t ∧ MemoryAs t r n word ∧ Frames [(r,n)] s t :=
  ⟨t,trace,readback,frame⟩

attribute [local irreducible] runCandidate56 in
private theorem step0 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 298).take 5) s t ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun _ => fp scaledHDScore) ∧ Frames [("candidate_vmul_20",131072)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate56 (primitive) 131072 s
  have runTrace : Trace (SinkPreparation.model rest) bounds
      (widthCandidate56 131072).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate56 (primitive) 131072 s bounds
        (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have ran := at_source runTrace widthCandidate56_exact
  have words : MemoryAs next.val "candidate_vmul_20" 131072 (fun _ => fp scaledHDScore) :=
    stageWordsCandidate56 (primitive) 131072 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vmul_20",131072)] s next.val :=
    one_write (frameCandidate56 (primitive) 131072 s)
  exact package "candidate_vmul_20" 131072 (fun _ => fp scaledHDScore) ran words frame

attribute [local irreducible] runCandidate57 in
private theorem step1 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 303).take 4) s t ∧
      MemoryAs t "candidate_vadd_6" 128 (fun i => signed ((i : Int)+128)) ∧ Frames [("candidate_vadd_6",128)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate57 (projectionRest primitive) 128 s
  have runTrace : Trace (SinkPreparation.model rest) bounds
      (widthCandidate57 128).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate57 (projectionRest primitive) 128 s bounds
        (Nat.le_refl _) (by decide +kernel)
  have ran := at_source runTrace widthCandidate57_exact
  have words : MemoryAs next.val "candidate_vadd_6" 128 (fun i => signed ((i : Int)+128)) :=
    stageWordsCandidate57 (projectionRest primitive) 128 s (Nat.le_refl _)
  have frame : Frames [("candidate_vadd_6",128)] s next.val :=
    one_write (frameCandidate57 (projectionRest primitive) 128 s)
  exact package "candidate_vadd_6" 128 (fun i => signed ((i : Int)+128)) ran words frame

attribute [local irreducible] runCandidate58 in
private theorem step2 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_6" 128 (fun i => signed ((i : Int)+128))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 307).take 4) s t ∧
      MemoryAs t "candidate_vsub_2" 128 (fun i => signed (i : Int)) ∧ Frames [("candidate_vsub_2",128)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate58 (projectionRest primitive) 128 s
  have runTrace : Trace (SinkPreparation.model rest) bounds
      (widthCandidate58 128).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate58 (projectionRest primitive) 128 s bounds
        (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have ran := at_source runTrace widthCandidate58_exact
  have words : MemoryAs next.val "candidate_vsub_2" 128 (fun i => signed (i : Int)) :=
    stageWordsCandidate58 (projectionRest primitive) 128 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vsub_2",128)] s next.val :=
    one_write (frameCandidate58 (projectionRest primitive) 128 s)
  exact package "candidate_vsub_2" 128 (fun i => signed (i : Int)) ran words frame

attribute [local irreducible] runCandidate59 in
private theorem step3 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsub_2" 128 (fun i => signed (i : Int))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 311).take 4) s t ∧
      MemoryAs t "candidate_vgt" 16384 (fun i => predicate (causalOff i)) ∧ Frames [("candidate_vgt",16384)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate59 (projectionRest primitive) 16384 s
  have runTrace : Trace (SinkPreparation.model rest) bounds
      (widthCandidate59 16384).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate59 (projectionRest primitive) 16384 s bounds
        (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have ran := at_source runTrace widthCandidate59_exact
  have words : MemoryAs next.val "candidate_vgt" 16384 (fun i => predicate (causalOff i)) :=
    stageWordsCandidate59 (projectionRest primitive) 16384 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vgt",16384)] s next.val :=
    one_write (frameCandidate59 (projectionRest primitive) 16384 s)
  exact package "candidate_vgt" 16384 (fun i => predicate (causalOff i)) ran words frame

attribute [local irreducible] runCandidate60 in
private theorem step4 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun i => predicate (causalOff i)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun _ => fp scaledHDScore)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 315).take 5) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) ∧ Frames [("candidate_vmasked_fill_2",131072)] s t := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  let next := runCandidate60 (projectionRest primitive) 131072 s
  have runTrace : Trace (SinkPreparation.model rest) bounds
      (widthCandidate60 131072).surfaceBody s next.val := by
    constructor
    · exact next.property
    · exact safeCandidate60 (projectionRest primitive) 131072 s bounds
        (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have ran := at_source runTrace widthCandidate60_exact
  have words : MemoryAs next.val "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) :=
    stageWordsCandidate60 (projectionRest primitive) 131072 s (Nat.le_refl _) input0 input1
  have frame : Frames [("candidate_vmasked_fill_2",131072)] s next.val :=
    one_write (frameCandidate60 (projectionRest primitive) 131072 s)
  exact package "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) ran words frame

def writes : List (RegionName × Nat) :=
  [("candidate_vmul_20",131072), ("candidate_vadd_6",128), ("candidate_vsub_2",128), ("candidate_vgt",16384), ("candidate_vmasked_fill_2",131072)]

theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 298).take 22) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) ∧ Frames writes s t := by
  obtain ⟨scaled,ran0,scaledWord,frame0⟩ := step0 rest s scores
  obtain ⟨row,ran1,rowWord,frame1⟩ := step1 rest scaled
  obtain ⟨compared,ran2,comparedWord,frame2⟩ := step2 rest row rowWord
  obtain ⟨flagged,ran3,flags,frame3⟩ := step3 rest compared comparedWord
  have shiftedScores := retain_words (frame1.append (frame2.append frame3)) (by decide) scaledWord
  obtain ⟨t,ran4,masked,frame4⟩ := step4 rest flagged flags shiftedScores
  have sameBlocks :
      ((Kernels.candidate.surfaceBody.drop 298).take 22) =
        (((Kernels.candidate.surfaceBody.drop 298).take 5) ++
          (((Kernels.candidate.surfaceBody.drop 303).take 4) ++
           (((Kernels.candidate.surfaceBody.drop 307).take 4) ++
            (((Kernels.candidate.surfaceBody.drop 311).take 4) ++
             ((Kernels.candidate.surfaceBody.drop 315).take 5))))) := rfl
  exact ⟨t,at_source (ran0.concat (ran1.concat (ran2.concat (ran3.concat ran4)))) sameBlocks.symm,
    masked,frame0.append (frame1.append (frame2.append (frame3.append frame4)))⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.FirstMask
