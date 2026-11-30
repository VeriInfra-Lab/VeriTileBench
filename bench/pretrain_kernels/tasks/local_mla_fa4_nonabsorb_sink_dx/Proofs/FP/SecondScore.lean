import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateScorePrefixes
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate64HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.SecondScore

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_sink_wgrad
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf headLane headLane32 newCausalWord scoreWord
   runCandidate64 runCandidate65 safeCandidate64 stageWordsCandidate64 stageWordsCandidate65 widthCandidate64_exact widthCandidate65_exact witnessRest candidateSecondHeadDotPorts candidateSecondScorePorts
   candidate64 candidate65 candidate66 candidate67 candidate68 candidate69 candidate70 candidate71
   candidateSecondHeadDot candidateSecondScore)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

private abbrev target := local_mla_fa4_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev bounds := local_mla_fa4_nonabsorb_sink_dsink.WitnessInput.bounds

private def dotNames : Renaming :=
  ⟨(Equiv.swap "r64_z" "r66_z").trans (Equiv.swap "r65_z" "r67_z")
      |>.trans (List.formPerm (["r64_value", "r66_value", "r68_value"] : List RegName))
      |>.trans (Equiv.swap "r65_value" "r67_value")
      |>.trans (Equiv.swap "r66_row" "r68_row")
      |>.trans (Equiv.swap "r66_col" "r68_col")
      |>.trans (Equiv.swap "r66_lane" "r68_lane")
      |>.trans (Equiv.swap "r66_group" "r68_group")
      |>.trans (Equiv.swap "r66_left" "r68_left")
      |>.trans (Equiv.swap "r66_right" "r68_right"),
    (Equiv.swap ("candidate_vto_copy_23" : RegionName) "candidate_vto_copy_27").trans
      (Equiv.swap "candidate_vto_copy_24" "candidate_vto_copy_28")⟩

private def maskNames : Renaming :=
  ⟨(List.formPerm (["r67_z", "r69_z", "r71_z", "r73_z"] : List RegName))
      |>.trans (List.formPerm (["r68_z", "r70_z", "r72_z"] : List RegName))
      |>.trans (List.formPerm (["r67_value", "r69_value", "r71_value", "r73_value"] : List RegName))
      |>.trans (List.formPerm (["r68_value", "r70_value", "r72_value"] : List RegName)),
    Equiv.swap "candidate_vmul_20" "candidate_vmul_21"⟩

private theorem dots_source :
    ProgramCorrespondence dotNames (candidate64.surfaceBody ++ candidate65.surfaceBody ++ candidate66.surfaceBody)
      ((target.drop 341).take 14) := by
  prove_register_correspondence

#axiomsClean dots_source

private theorem mask_source :
    ProgramCorrespondence maskNames
      (candidate67.surfaceBody ++ candidate68.surfaceBody ++ candidate69.surfaceBody ++ candidate70.surfaceBody ++
        candidate71.surfaceBody) ((target.drop 355).take 22) := by
  prove_register_correspondence

#axiomsClean mask_source

private theorem dot_capacity :
    ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ sourceBounds dotNames bounds r :=
  covered (by decide +kernel)

private theorem mask_capacity :
    ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ sourceBounds maskNames bounds r :=
  covered (by decide +kernel)

private theorem layout :
    (target.drop 341).take 14 ++ (target.drop 355).take 22 = (target.drop 341).take 36 := rfl

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_dsink.Kernels.candidate relabel in
private theorem dots (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 14) s t ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) ∧
      MemoryAs t "candidate_vto_copy_27" 196608
        (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_28" 196608
        (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
  let seed := relabel dotNames.symm s
  let primitive := witnessRest (projectionRest (literalRest rest))
  have input : MemoryAs seed "candidate_vcat_2" 393216
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    source_memory (names := dotNames) (by decide +kernel) query
  obtain ⟨a, ran, words, _⟩ := candidateSecondHeadDot (projectionRest (literalRest rest))
    (sourceBounds dotNames bounds) dot_capacity seed input
    (source_memory (names := dotNames) (by decide +kernel) keys)
  have rearranged : Trace (model rest) (sourceBounds dotNames bounds)
      (candidate64.surfaceBody ++ (candidate65.surfaceBody ++ candidate66.surfaceBody)) seed a := by
    simpa only [List.append_assoc] using ran
  obtain ⟨q, prep, restRun⟩ := split rearranged
  let measured := runCandidate64 primitive 196608 seed
  have same : measured.val = q := Option.some.inj
    ((show run (model rest) candidate64.surfaceBody seed = some measured.val by
      rw [← widthCandidate64_exact]
      exact measured.property).symm.trans prep.ran)
  have known := stageWordsCandidate64 primitive 196608 seed (Nat.le_refl _) input
  have readback : MemoryAs a "candidate_vto_copy_23" 196608
      (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))) :=
    ProjectionBoundary.keep restRun (by decide +kernel) (same ▸ known)
  obtain ⟨k, keyCast, lastDot⟩ := split restRun
  let keyMeasured := runCandidate65 primitive 196608 q
  have keyState : keyMeasured.val = k := Option.some.inj
    ((show run (model rest) candidate65.surfaceBody q = some keyMeasured.val by
      rw [← widthCandidate65_exact]
      exact keyMeasured.property).symm.trans keyCast.ran)
  have keyWords := stageWordsCandidate65 primitive 196608 q (Nat.le_refl _)
    (ProjectionBoundary.keep prep (by decide +kernel)
      (source_memory (names := dotNames) (by decide +kernel) keys))
  have readKey := ProjectionBoundary.keep lastDot (by decide +kernel) (keyState ▸ keyWords)
  exact ⟨relabel dotNames a, dots_source.transfer_trace (model rest) bounds s a ran.ran ran.safe,
    target_memory (names := dotNames) (by decide +kernel) words,
    target_memory (names := dotNames) (by decide +kernel) readback,
    target_memory (names := dotNames) (by decide +kernel) readKey⟩

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_dsink.Kernels.candidate relabel in
private theorem mask (rest : Algebra Word) (s : State Word)
    (words : MemoryAs s "candidate_vbmm_4" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model rest) bounds ((target.drop 355).take 22) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
  let seed := relabel maskNames.symm s
  obtain ⟨a, ran, scores, _⟩ := candidateSecondScore (projectionRest (literalRest rest))
    (sourceBounds maskNames bounds) mask_capacity seed
    (source_memory (names := maskNames) (by decide +kernel) words)
  exact ⟨relabel maskNames a, mask_source.transfer_trace (model rest) bounds s a ran.ran ran.safe,
    target_memory (names := maskNames) (by decide +kernel) scores⟩

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_dsink.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧
      MemoryAs t "candidate_vto_copy_27" 196608
        (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_28" 196608
        (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
  obtain ⟨a, before, words, savedQuery, savedKey⟩ := dots rest s query keys
  obtain ⟨t, after, scores⟩ := mask rest a words
  exact ⟨t, pin (before.concat after) layout, scores,
    ProjectionBoundary.keep after (by decide +kernel) savedQuery,
    ProjectionBoundary.keep after (by decide +kernel) savedKey⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.SecondScore
