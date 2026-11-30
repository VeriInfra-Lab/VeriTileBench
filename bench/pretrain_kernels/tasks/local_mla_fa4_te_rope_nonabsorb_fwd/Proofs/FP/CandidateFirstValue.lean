import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateFirstValue

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def swaps : List (RegName × RegName) :=
  [("r63_row", "r72_row"), ("r63_col", "r72_col"), ("r63_lane", "r72_lane"),
   ("r63_group", "r72_group"), ("r63_left", "r72_left"), ("r63_right", "r72_right"),
   ("r63_value", "r72_value")]

private def names : Renaming :=
  ⟨swaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    ((Equiv.swap ("candidate_vbmm_3" : RegionName) "candidate_vbmm_5").trans
      (Equiv.swap "candidate_vbmm_1" "candidate_vbmm_3")).trans
        (Equiv.swap "candidate_vto_copy_22" "candidate_vto_copy_30")⟩

private abbrev bounds := BufferBounds.bounds
private abbrev donorLimits := sourceBounds names bounds

private theorem source :
    ProgramCorrespondence names candidate63.surfaceBody ((SourceLayout.candidate.drop 371).take 4) := by
  prove_reduction_correspondence

private theorem value_port :
    names.regions "candidate_vbmm_1" = "candidate_vbmm_3" := by decide +kernel

private theorem result_port :
    names.regions "candidate_vbmm_3" = "candidate_vbmm_5" := by decide +kernel

private theorem weight (j : Fin 128) : CandidateFirstRow.weight16 j = weight16 j := by
  by_cases first : j.val = 0
  · simp only [CandidateFirstRow.weight16, weight16, firstProbability, if_pos first]
    decide +kernel
  · simp only [CandidateFirstRow.weight16, weight16, firstProbability, if_neg first]
    decide +kernel

#axiomsClean source
#axiomsClean value_port
#axiomsClean result_port
#axiomsClean weight

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (probabilities : CandidateFirstRow.FirstRow s "candidate_vto_copy_30" 8
      (fun j => bf (CandidateFirstRow.weight16 j)))
    (values : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) bounds ((SourceLayout.candidate.drop 371).take 4) s t ∧
      CandidateFirstRow.FirstRow t "candidate_vbmm_5" 8 (fun _ => bf plus16) := by
  have left : FirstHeadRows (relabel names.symm s) "candidate_vto_copy_22" 8
      (fun j => bf (weight16 j)) := by
    intro g j
    have lookup := relabel_mem names.symm s "candidate_vto_copy_30" (g.val * 16384 + j.val)
    change (relabel names.symm s).mem "candidate_vto_copy_22" (g.val * 16384 + j.val) =
      s.mem "candidate_vto_copy_30" (g.val * 16384 + j.val) at lookup
    exact lookup.trans ((probabilities g j).trans (congrArg bf (weight j)))
  have right := source_memory value_port values
  obtain ⟨t, ran, _, data⟩ := runOutputCandidate63 rest donorLimits (relabel names.symm s)
    left right (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨done, safe⟩ := source.transfer (model rest) bounds s t ran.ran ran.safe
  refine ⟨relabel names t, ⟨done, safe⟩, ?_⟩
  intro g j
  rw [← result_port, relabel_mem]
  exact data g j

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateFirstValue

