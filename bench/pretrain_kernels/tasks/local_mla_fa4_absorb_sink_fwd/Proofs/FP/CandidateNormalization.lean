import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateNormalizeScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateWeightStores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs FirstHeadRows newCausalWord fp bf weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open RenamedMemory (source_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 15000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def firstNames : Renaming :=
  ⟨(List.formPerm (["r63_value", "r64_value", "r65_value", "r66_value", "r67_value"] : List RegName))
      |>.trans (List.formPerm (["r63_z", "r64_z", "r65_z", "r66_z", "r67_z"] : List RegName))
      |>.trans (List.formPerm (["r65_lane", "r66_lane"] : List RegName))
      |>.trans (List.formPerm (["r65_maximum", "r66_maximum"] : List RegName))
      |>.trans (List.formPerm (["r65_row_values", "r66_row_values"] : List RegName))
      |>.trans (List.formPerm (["r65_total", "r66_total"] : List RegName))
      |>.trans (List.formPerm (["r65_weights", "r66_weights"] : List RegName)),
    (List.formPerm (["candidate_vcat_2", "candidate_vcat_4"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_26"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_25", "candidate_vto_copy_27"] : List RegionName))⟩

private theorem first_source :
    ProgramCorrespondence firstNames ((donor.drop 320).take 26)
      ((Kernels.candidate.surfaceBody.drop 329).take 26) := by
  prove_reduction_correspondence

private theorem first_parts :
    (donor.drop 320).take 21 ++ (donor.drop 341).take 5 =
      (donor.drop 320).take 26 := rfl

theorem first (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (Model.backend rest) bounds ((Kernels.candidate.surfaceBody.drop 329).take 26) s t ∧
      FirstHeadRows t "candidate_vto_copy_27" 8 (fun j => bf (weight16 j)) := by
  let seed := relabel firstNames.symm s
  let limits := sourceBounds firstNames bounds
  have cap : CandidateNormalizeScores.FirstCapacity limits := by constructor <;> decide +kernel
  obtain ⟨a,normalized,probabilities,_⟩ := CandidateNormalizeScores.first (withKeyWidth rest)
    limits seed cap (source_memory (by decide +kernel) scores) (source_memory (by decide +kernel) sink)
  rw [Model.sink_model rest] at normalized
  obtain ⟨t,narrowed,weights,_⟩ := CandidateWeightStores.first (Model.primitive rest)
    limits a (by decide +kernel) (by decide +kernel) probabilities
  have ran := normalized.concat narrowed
  rw [first_parts] at ran
  exact ⟨relabel firstNames t, first_source.transfer_trace (Model.backend rest) bounds s t ran.ran ran.safe,
    fun g j => by
      rw [← show firstNames.regions "candidate_vto_copy_25" = "candidate_vto_copy_27" by decide +kernel, relabel_mem]
      exact weights g j⟩

#axiomsClean first

private def secondNames : Renaming :=
  ⟨(List.formPerm (["r76_value", "r81_value"] : List RegName))
      |>.trans (List.formPerm (["r76_z", "r81_z"] : List RegName))
      |>.trans (List.formPerm (["r77_value", "r82_value"] : List RegName))
      |>.trans (List.formPerm (["r77_z", "r82_z"] : List RegName))
      |>.trans (List.formPerm (["r78_lane", "r83_lane"] : List RegName))
      |>.trans (List.formPerm (["r78_maximum", "r83_maximum"] : List RegName))
      |>.trans (List.formPerm (["r78_row_values", "r83_row_values"] : List RegName))
      |>.trans (List.formPerm (["r78_total", "r83_total"] : List RegName))
      |>.trans (List.formPerm (["r78_value", "r83_value"] : List RegName))
      |>.trans (List.formPerm (["r78_weights", "r83_weights"] : List RegName))
      |>.trans (List.formPerm (["r78_z", "r83_z"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r84_value"] : List RegName))
      |>.trans (List.formPerm (["r79_z", "r84_z"] : List RegName)),
    (List.formPerm (["candidate_vcat_3", "candidate_vcat_5"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_28", "candidate_vto_copy_32"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_33"] : List RegionName))⟩

private theorem second_source :
    ProgramCorrespondence secondNames ((donor.drop 386).take 26)
      ((Kernels.candidate.surfaceBody.drop 422).take 26) := by
  prove_reduction_correspondence

private theorem second_parts :
    (donor.drop 386).take 21 ++ (donor.drop 407).take 5 =
      (donor.drop 386).take 26 := rfl

theorem second (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (Model.backend rest) bounds ((Kernels.candidate.surfaceBody.drop 422).take 26) s t ∧
      FirstHeadRows t "candidate_vto_copy_33" 8 (fun j => bf (weight16 j)) := by
  let seed := relabel secondNames.symm s
  let limits := sourceBounds secondNames bounds
  have cap : CandidateNormalizeScores.SecondCapacity limits := by constructor <;> decide +kernel
  obtain ⟨a,normalized,probabilities,_⟩ := CandidateNormalizeScores.second (withKeyWidth rest)
    limits seed cap (source_memory (by decide +kernel) scores) (source_memory (by decide +kernel) sink)
  rw [Model.sink_model rest] at normalized
  obtain ⟨t,narrowed,weights,_⟩ := CandidateWeightStores.second (Model.primitive rest)
    limits a (by decide +kernel) (by decide +kernel) probabilities
  have ran := normalized.concat narrowed
  rw [second_parts] at ran
  exact ⟨relabel secondNames t, second_source.transfer_trace (Model.backend rest) bounds s t ran.ran ran.safe,
    fun g j => by
      rw [← show secondNames.regions "candidate_vto_copy_29" = "candidate_vto_copy_33" by decide +kernel, relabel_mem]
      exact weights g j⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateNormalization
