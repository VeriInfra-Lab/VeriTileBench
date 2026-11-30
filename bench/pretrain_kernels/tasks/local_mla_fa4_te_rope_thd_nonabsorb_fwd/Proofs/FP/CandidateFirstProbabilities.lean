import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateFirstProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp scoreWord model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody

private def registers : List (RegName × RegName) :=
  [("r68_value", "r67_value"),
   ("r68_z", "r67_z"),
   ("r69_value", "r68_value"),
   ("r69_z", "r68_z"),
   ("r70_value", "r69_value"),
   ("r70_z", "r69_z"),
   ("r71_value", "r70_value"),
   ("r71_z", "r70_z"),
   ("r72_value", "r71_value"),
   ("r72_z", "r71_z"),
   ("r73_lane", "r72_lane"),
   ("r73_maximum", "r72_maximum"),
   ("r73_row_values", "r72_row_values"),
   ("r73_total", "r72_total"),
   ("r73_value", "r72_value"),
   ("r73_weights", "r72_weights"),
   ("r73_z", "r72_z"),
   ("r74_value", "r73_value"),
   ("r74_z", "r73_z")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vadd_7", "candidate_vbmm_4"), ("candidate_vadd_8", "candidate_vadd_7"),
   ("candidate_vto_copy_32", "candidate_vto_copy_30")]

private def names : Renaming :=
  ⟨registers.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regions.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vadd_8", "candidate_vsub_4", "candidate_vgt",
   "candidate_vmul_23", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vto_copy_32"]

private theorem capacity (r : RegionName) (h : r ∈ ports) :
    oldBounds r = sourceBounds names bounds r := by
  have allFit : ports.all (fun p => decide (oldBounds p = sourceBounds names bounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFit r h)

private theorem bind (shifted : Bool) :
    ProgramCorrespondence names ((oldBody shifted).drop 352 |>.take 38)
      ((SourceLayout.candidateBody shifted).drop 343 |>.take 38) := by
  cases shifted <;> prove_reduction_correspondence

private theorem caps {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds (sourceBounds names bounds) ((oldBody shifted).drop 352 |>.take 38) := by
  cases shifted <;> prove_bound_transfer capacity

theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (first : CandidateFirstRow.First s "candidate_vbmm_4" (fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) bounds ((SourceLayout.candidateBody shifted).drop 343 |>.take 38) s t ∧
      CandidateFirstRow.FirstRow t "candidate_vto_copy_30" 8 (fun i => bf (CandidateFirstRow.weight16 i)) := by
  have input : CandidateFirstRow.First (relabel names.symm s) "candidate_vadd_7" (fp scoreWord) := by
    intro g
    have address := relabel_mem names.symm s "candidate_vbmm_4" (g.val * 2304)
    rw [show names.symm.regions "candidate_vbmm_4" = "candidate_vadd_7" by decide +kernel] at address
    exact address.trans (first g)
  obtain ⟨t, ran, probabilities⟩ := CandidateFirstAttention.probabilities rest shifted (relabel names.symm s) input
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace (model (witnessRest rest)) oldBounds
    (sourceBounds names bounds) _ (caps shifted) _ ran.safe
  obtain ⟨actual, bounded⟩ := (bind shifted).transfer (model (witnessRest rest)) bounds s t ran.ran safe
  refine ⟨relabel names t, ⟨actual, bounded⟩, ?_⟩
  intro g i
  have same := relabel_mem names t "candidate_vto_copy_32" (g.val * 2304 + i.val)
  rw [show names.regions "candidate_vto_copy_32" = "candidate_vto_copy_30" by decide +kernel] at same
  exact same.trans (probabilities g i)

#axiomsClean capacity
#axiomsClean bind
#axiomsClean caps
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateFirstProbabilities
