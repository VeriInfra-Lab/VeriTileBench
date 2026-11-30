import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidatePostAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody

private theorem normalizer_source :
    ProgramCorrespondence local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizersNames
      ((donor.drop 451).take 5) ((target.drop 483).take 5) :=
  local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizers

private def normalizerPorts : List RegionName :=
  ["candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vcat_10"]

private theorem normalizer_capacity (r : RegionName) (used : r ∈ normalizerPorts) :
    former r = sourceBounds local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizersNames limits r := by
  have checked : normalizerPorts.all (fun p =>
      decide (former p = sourceBounds local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizersNames limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem normalizer_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizersNames limits) ((donor.drop 451).take 5) := by
  prove_bound_transfer normalizer_capacity

attribute [local irreducible] Kernels.candidate relabel in
theorem normalizers (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vlogsumexp" 1024 lseCell)
    (right : MemoryAs s "candidate_vlogsumexp_1" 1024 lseCell) :
    ∃ t, Trace (model rest) limits ((target.drop 483).take 5) s t ∧
      MemoryAs t "candidate_vcat_5" 2048 (fun i => lseCell (i / 8)) := by
  let names := local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource.joinNormalizersNames
  let seed := relabel names.symm s
  obtain ⟨t, ran, words⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs.normalizers rest seed
      (source_memory (names := names) (by decide +kernel) left)
      (source_memory (names := names) (by decide +kernel) right)
  have safe := trace (model rest) former (sourceBounds names limits) _ (normalizer_bounds (model rest)) seed ran.safe
  exact ⟨relabel names t, normalizer_source.transfer_trace (model rest) limits s t ran.ran safe,
    target_memory (names := names) (by decide +kernel) words⟩

private abbrev valueBody := (local_mla_fa4_absorb_reuse_sink_dsink.Kernels.candidate.surfaceBody.drop 478).take 5
private abbrev oldLimits := local_mla_fa4_absorb_reuse_sink_dsink.ReferenceTransport.bounds

private theorem value_binding : valueBody = (target.drop 478).take 5 := rfl

private def valuePorts : List RegionName := ["candidate_vmm_4", "candidate_vmm_6", "candidate_vcat_4"]

private theorem value_capacity (r : RegionName) (used : r ∈ valuePorts) : oldLimits r = limits r := by
  have checked : valuePorts.all (fun p => decide (oldLimits p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem value_safe (M : Algebra Word) : Transfers M oldLimits limits valueBody := by
  prove_bound_transfer value_capacity

attribute [local irreducible] Kernels.candidate in
theorem values (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vmm_4" 524288 (fun i => bf (local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueDots.rowWord i)))
    (second : MemoryAs s "candidate_vmm_6" 524288 (fun i => bf (local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueDots.rowWord i))) :
    ∃ t, Trace (model rest) limits ((target.drop 478).take 5) s t ∧
      MemoryAs t "candidate_vcat_4" 1048576 (fun i => bf (local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin.word i)) := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin.execute rest s first second
  have safe := trace (model rest) oldLimits limits valueBody (value_safe _) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ value_binding, words⟩

#axiomsClean values
#axiomsClean normalizers

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidatePostAttention
