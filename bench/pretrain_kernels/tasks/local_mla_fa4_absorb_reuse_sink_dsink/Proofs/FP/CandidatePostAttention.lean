import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidatePostAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
attribute [local irreducible] Transfers

private abbrev former := ReferenceTransport.oldBounds
private abbrev limits := ReferenceTransport.bounds
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout.candidate
private abbrev target := Kernels.candidate.surfaceBody

private def normalizerPorts : List RegionName :=
  ["candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vcat_10"]

private theorem normalizer_capacity (r : RegionName) (used : r ∈ normalizerPorts) :
    former r = sourceBounds CandidateSource.joinNormalizersNames limits r := by
  have checked : normalizerPorts.all (fun p =>
      decide (former p = sourceBounds CandidateSource.joinNormalizersNames limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem normalizer_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.joinNormalizersNames limits) ((donor.drop 451).take 5) := by
  prove_bound_transfer normalizer_capacity

private def gradientPorts : List RegionName := ["input1", "candidate_vto_copy_6", "candidate_vmm_8"]

private theorem gradient_capacity (r : RegionName) (used : r ∈ gradientPorts) :
    former r = sourceBounds CandidateSource.gradientProjectionNames limits r := by
  have checked : gradientPorts.all (fun p =>
      decide (former p = sourceBounds CandidateSource.gradientProjectionNames limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem gradient_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.gradientProjectionNames limits) ((donor.drop 266).take 8) := by
  prove_bound_transfer gradient_capacity

attribute [local irreducible] Kernels.candidate relabel in
theorem normalizers (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vlogsumexp" 1024 lseCell)
    (right : MemoryAs s "candidate_vlogsumexp_1" 1024 lseCell) :
    ∃ t, Trace (model rest) limits ((target.drop 483).take 5) s t ∧
      MemoryAs t "candidate_vcat_5" 2048 (fun i => lseCell (i / 8)) := by
  let names := CandidateSource.joinNormalizersNames
  let seed := relabel names.symm s
  obtain ⟨t, ran, words⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.normalizers rest seed
      (source_memory (names := names) (by decide +kernel) left)
      (source_memory (names := names) (by decide +kernel) right)
  have safe := trace (model rest) former (sourceBounds names limits) _ (normalizer_bounds (model rest)) seed ran.safe
  exact ⟨relabel names t, CandidateSource.joinNormalizers.transfer_trace (model rest) limits s t ran.ran safe,
    target_memory (names := names) (by decide +kernel) words⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem gradient (rest : Algebra Word) (s : State Word)
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((target.drop 492).take 8) s t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun _ => bf plus16) := by
  let names := CandidateSource.gradientProjectionNames
  let seed := relabel names.symm s
  obtain ⟨t, ran, words⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateGradientProjection.execute rest seed
      (source_memory (names := names) (by decide +kernel) upstream)
      (source_memory (names := names) (by decide +kernel) weight)
  have safe := trace (model rest) former (sourceBounds names limits) _ (gradient_bounds (model rest)) seed ran.safe
  exact ⟨relabel names t, CandidateSource.gradientProjection.transfer_trace (model rest) limits s t ran.ran safe,
    target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean normalizers
#axiomsClean gradient

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidatePostAttention
