import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseGradientProjection (projectedWeight)
open SparseOverflowWords (upstream projected)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

private abbrev donor := (SparseOverflowProjection.donorBody.drop 328).take 8
private abbrev limits := BufferBounds.bounds
private abbrev former := SparseOverflowProjection.donorBounds
private abbrev originalBody := (Kernels.original.surfaceBody.drop 378).take 8
private abbrev candidateBody := (Kernels.candidate.surfaceBody.drop 256).take 8
private abbrev originalNames := local_mla_fa4_absorb_vs_nonabsorb_wgrad.ReferenceSparseProjection.names
private abbrev candidateNames := local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseProjection.names

private theorem original_matches : ProgramCorrespondence originalNames donor originalBody := by
  prove_reduction_correspondence

private theorem candidate_matches : ProgramCorrespondence candidateNames donor candidateBody := by
  prove_reduction_correspondence

private def ports : List RegionName := ["input1", "vmm_5", "vto_copy_6"]

private theorem original_capacity (r : RegionName) (inside : r ∈ ports) :
    former r = sourceBounds originalNames limits r := by
  have checked : ports.all (fun port => decide (former port = sourceBounds originalNames limits port)) =
      Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem candidate_capacity (r : RegionName) (inside : r ∈ ports) :
    former r = sourceBounds candidateNames limits r := by
  have checked : ports.all (fun port => decide (former port = sourceBounds candidateNames limits port)) =
      Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

attribute [local irreducible] Transfers

private theorem original_checks (M : Algebra Word) :
    Transfers M former (sourceBounds originalNames limits) donor := by
  prove_bound_transfer original_capacity

private theorem candidate_checks (M : Algebra Word) :
    Transfers M former (sourceBounds candidateNames limits) donor := by
  prove_bound_transfer candidate_capacity

attribute [local irreducible] relabel in
private theorem execute (rest : Algebra Word) (s : State Word) (names : Renaming)
    (code : List ComputeStmt) (coefficient result : RegionName)
    (input : names.regions "input1" = "input1")
    (weight : names.regions "vto_copy_6" = coefficient) (output : names.regions "vmm_5" = result)
    (binding : ProgramCorrespondence names donor code)
    (checked : Transfers (model rest) former (sourceBounds names limits) donor)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (upstream i)))
    (weights : MemoryAs s coefficient 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model rest) limits code s t ∧
      MemoryAs t result 262144 (fun i => bf (projected i)) := by
  obtain ⟨t, ran, words⟩ := SparseOverflowProjection.execute rest (relabel names.symm s)
    (source_memory input gradient) (source_memory weight weights)
  have safe := trace (model rest) former (sourceBounds names limits) donor checked _ ran.safe
  exact ⟨relabel names t, binding.transfer_trace (model rest) limits s t ran.ran safe,
    target_memory output words⟩

theorem original (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (upstream i)))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model rest) limits originalBody s t ∧
      MemoryAs t "vmm_4" 262144 (fun i => bf (projected i)) :=
  execute rest s originalNames originalBody "vto_copy_6" "vmm_4"
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    original_matches (original_checks _) gradient weights

theorem candidate (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (upstream i)))
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf (projectedWeight i))) :
    ∃ t, Trace (model rest) limits candidateBody s t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun i => bf (projected i)) :=
  execute rest s candidateNames candidateBody "candidate_vto_copy_6" "candidate_vmm_8"
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    candidate_matches (candidate_checks _) gradient weights

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowProjectionSource
