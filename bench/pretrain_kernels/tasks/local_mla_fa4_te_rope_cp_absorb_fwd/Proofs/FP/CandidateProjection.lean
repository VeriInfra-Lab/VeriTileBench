import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ProjectionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidateProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth withKeyWidth)
open ProjectionSource (machine body)
open ProjectionBinding (names)
open ReferenceSource (slice former limits)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 18000000
attribute [local irreducible] relabel

private theorem input_field {s : State Word} {a b : RegionName} {n : Nat} {words : Nat → Cell Word}
    (same : names.regions a = b) (data : MemoryAs s b n words) :
    MemoryAs (relabel names.symm s) a n words := by
  intro i hi
  have back := relabel_mem names.symm s b i
  have bToA : names.symm.regions b = a := by
    change names.regions.symm b = a
    rw [← same, Equiv.symm_apply_apply]
  rwa [bToA, data i hi] at back

private theorem output_field {s : State Word} {a : RegionName} {n : Nat} {words : Nat → Cell Word}
    (same : names.regions a = a) (data : MemoryAs s a n words) :
    MemoryAs (relabel names s) a n words := by
  intro i hi
  have changed := relabel_mem names s a i
  rw [same] at changed
  exact changed.trans (data i hi)

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (prepared : Prepared "candidate_" s)
    (indexed : MemoryAs s "candidate_vindex_1" 65536 (fun i => bf (tokens i))) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 122 106) s t ∧
      ProjectedRun.Result "candidate_" t := by
  let operand : ProjectedRun.Operands "candidate_" (relabel names.symm s) :=
    { tokens := input_field (by decide +kernel) indexed
      queryWeight := input_field (by decide +kernel) prepared.queryWeight
      queryGain := input_field (by decide +kernel) prepared.queryGain
      queryHeads := input_field (by decide +kernel) prepared.queryHeads
      keyWeight := input_field (by decide +kernel) prepared.keyWeight
      keyGain := input_field (by decide +kernel) prepared.keyGain
      keyHeads := input_field (by decide +kernel) prepared.keyHeads
      outputWeight := input_field (by decide +kernel) prepared.outputWeight }
  let M := primitive (withKeyWidth rest)
  have divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth :=
    ReferenceSource.literal_width rest
  obtain ⟨t, ran, result⟩ := ProjectedRun.candidate M Bool.true (relabel names.symm s) divisor operand
  have verified : Trace (machine rest) former (slice ProjectionBinding.before 80 106)
      (relabel names.symm s) t := ran
  have moved := (ProjectionBinding.corresponds reuse).transfer_trace (machine rest) (limits reuse) s t
    verified.ran (trace _ _ _ _ (ProjectionBinding.bounded reuse (machine rest)) _ verified.safe)
  exact ⟨relabel names t, moved,
    { query := output_field (by decide +kernel) result.query
      latent := output_field (by decide +kernel) result.latent
      normalized := output_field (by decide +kernel) result.normalized
      keyHeads := output_field (by decide +kernel) result.keyHeads
      outputWeight := output_field (by decide +kernel) result.outputWeight }⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidateProjection
