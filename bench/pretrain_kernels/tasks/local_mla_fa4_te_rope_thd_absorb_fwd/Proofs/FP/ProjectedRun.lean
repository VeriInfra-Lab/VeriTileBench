import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectedRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open ProjectionCorrespondence (names)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev limits := BufferBounds.bounds

private theorem start_relabel (p : Renaming) {s : State Word} {old current : RegionName} {size : Nat}
    {word : Nat → Cell Word} (same : p.regions old = current)
    (data : MemoryAs s current size word) : MemoryAs (relabel p.symm s) old size word := by
  intro i hi
  have inverse : p.symm.regions current = old :=
    (congrArg p.regions.symm same).symm.trans (p.regions.symm_apply_apply old)
  have address := congrArg (fun r => (relabel p.symm s).mem r i) inverse
  exact address.symm.trans ((relabel_mem p.symm s current i).trans (data i hi))

private theorem result_relabel (p : Renaming) {s : State Word} {old current : RegionName} {size : Nat}
    {word : Nat → Cell Word} (same : p.regions old = current)
    (data : MemoryAs s old size word) : MemoryAs (relabel p s) current size word := by
  intro i hi
  have address := congrArg (fun r => (relabel p s).mem r i) same
  exact address.symm.trans ((relabel_mem p s old i).trans (data i hi))

private theorem prepared_names :
    names.regions "input0" = "input0" ∧
    names.regions "candidate_vto_copy" = "vto_copy" ∧
    names.regions "candidate_vto_copy_1" = "vto_copy_1" ∧
    names.regions "candidate_vto_copy_2" = "vto_copy_2" ∧
    names.regions "candidate_vto_copy_3" = "vto_copy_3" ∧
    names.regions "candidate_vto_copy_4" = "vto_copy_4" ∧
    names.regions "candidate_vto_copy_5" = "vto_copy_5" ∧
    names.regions "candidate_vto_copy_6" = "vto_copy_6" := by
  decide +kernel

private theorem result_names :
    names.regions "candidate_vmm_1" = "vmm_1" ∧
    names.regions "candidate_vmm_2" = "vmm_2" ∧
    names.regions "candidate_vto_copy_23" = "vto_copy_23" := by
  decide +kernel

#axiomsClean prepared_names
#axiomsClean result_names

attribute [local irreducible] SourceLayout.candidateBody SourceLayout.referenceBody
  ProjectionCorrespondence.names RegisterRenaming.relabel in
theorem reference (M : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (prepared : Prepared "" s) :
    ∃ t, Trace (model M) limits (ProjectionCorrespondence.reference shifted) s t ∧ Result "" t := by
  obtain ⟨input, queryWeight, queryGain, queryHeads, keyWeight, keyGain, keyHeads, outputWeight⟩ :=
    prepared_names
  obtain ⟨query, latent, normalized⟩ := result_names
  have ready : Prepared "candidate_" (relabel names.symm s) :=
    { tokens := start_relabel names input prepared.tokens
      queryWeight := start_relabel names queryWeight prepared.queryWeight
      queryGain := start_relabel names queryGain prepared.queryGain
      queryHeads := start_relabel names queryHeads prepared.queryHeads
      keyWeight := start_relabel names keyWeight prepared.keyWeight
      keyGain := start_relabel names keyGain prepared.keyGain
      keyHeads := start_relabel names keyHeads prepared.keyHeads
      outputWeight := start_relabel names outputWeight prepared.outputWeight }
  obtain ⟨t, ran, words⟩ := candidate M shifted (relabel names.symm s) divisor ready
  exact ⟨relabel names t, ProjectionCorrespondence.execute (model M) shifted s t ran,
    { query := result_relabel names query words.query
      latent := result_relabel names latent words.latent
      normalized := result_relabel names normalized words.normalized
      keyHeads := result_relabel names keyHeads words.keyHeads
      outputWeight := result_relabel names outputWeight words.outputWeight }⟩

#axiomsClean start_relabel
#axiomsClean result_relabel
#axiomsClean reference

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectedRun
