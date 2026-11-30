import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateScorePrefixes
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateSecondScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf headLane newCausalWord scoreWord candidateSecondHeadDotPorts candidateSecondScorePorts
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

private abbrev target := Kernels.candidate.surfaceBody
private abbrev bounds := WitnessInput.bounds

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

attribute [local irreducible] Kernels.candidate relabel in
private theorem dots (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 14) s t ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) := by
  let seed := relabel dotNames.symm s
  obtain ⟨a, ran, words, _⟩ := candidateSecondHeadDot (projectionRest (literalRest rest))
    (sourceBounds dotNames bounds) dot_capacity seed
    (source_memory (names := dotNames) (by decide +kernel) query)
    (source_memory (names := dotNames) (by decide +kernel) keys)
  exact ⟨relabel dotNames a, dots_source.transfer_trace (model rest) bounds s a ran.ran ran.safe,
    target_memory (names := dotNames) (by decide +kernel) words⟩

attribute [local irreducible] Kernels.candidate relabel in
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

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
  obtain ⟨a, before, words⟩ := dots rest s query keys
  obtain ⟨t, after, scores⟩ := mask rest a words
  exact ⟨t, pin (before.concat after) layout, scores⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateSecondScore
