import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk9
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateOutput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private def registerSwaps : List (RegName × RegName) :=
  [("r75_z", "r84_z"), ("r75_value", "r84_value"),
   ("r76_row", "r85_row"), ("r76_col", "r85_col"), ("r76_lane", "r85_lane"),
   ("r76_left", "r85_left"), ("r76_right", "r85_right"), ("r76_value", "r85_value")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (Equiv.swap ("candidate_vbmm_5" : RegionName) "candidate_vbmm_7").trans
      (Equiv.swap "candidate_vbmm_3" "candidate_vbmm_5")⟩

private abbrev donor := candidate75.surfaceBody ++ (candidate76.surfaceBody ++ candidate77.surfaceBody)
private abbrev limits := BufferBounds.bounds
private abbrev donorLimits := VeriTile.Triton.FP.NonAbsorbWideScore.bounds

private theorem source :
    ProgramCorrespondence names donor (SourceLayout.candidate.drop 431) := by
  prove_reduction_correspondence

private def ports : List RegionName :=
  ["candidate_vbmm_3", "candidate_vbmm_5", "candidate_vcat_4", "candidate_vto_copy_6",
    "candidate_vmm_3", "out"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    donorLimits r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (donorLimits p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem transfers (M : Algebra Word) :
    Transfers M donorLimits (sourceBounds names limits) donor := by
  prove_bound_transfer capacity

private theorem weights_port :
    names.regions "candidate_vto_copy_6" = "candidate_vto_copy_6" := by decide +kernel

private theorem output_port : names.regions "out" = "out" := by decide +kernel

#axiomsClean source
#axiomsClean capacity
#axiomsClean transfers
#axiomsClean weights_port
#axiomsClean output_port

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (heads : FirstHeadRows s "candidate_vbmm_5" 8 (fun _ => bf plus16))
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) limits (SourceLayout.candidate.drop 431) s t ∧
      t.mem "out" 0 = bf plus16 := by
  have h : FirstHeadRows (relabel names.symm s) "candidate_vbmm_3" 8 (fun _ => bf plus16) := by
    intro g j
    have lookup := relabel_mem names.symm s "candidate_vbmm_5" (g.val * 16384 + j.val)
    change (relabel names.symm s).mem "candidate_vbmm_3" (g.val * 16384 + j.val) =
      s.mem "candidate_vbmm_5" (g.val * 16384 + j.val) at lookup
    exact lookup.trans (heads g j)
  obtain ⟨t, old, observed⟩ := candidate_chunk9 rest donorLimits witness_fits (relabel names.symm s)
    h (source_memory weights_port weights)
  let M := model (witnessRest rest)
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M donorLimits
    (sourceBounds names limits) donor (transfers M) _ old.safe
  obtain ⟨ran, bounded⟩ := source.transfer M limits s t old.ran safe
  refine ⟨relabel names t, ⟨ran, bounded⟩, ?_⟩
  rw [← output_port, relabel_mem]
  exact observed

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateOutput

