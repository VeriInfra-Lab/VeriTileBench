import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.SharedReorder
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QueryRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidateProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens headLane initialLatent keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Prepared)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open ProjectionSource (body machine)
open ProjectionBinding (names)
open ReferenceSource (former limits)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedIndices sortedValues)

noncomputable section
set_option maxRecDepth 32000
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

def KeyWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))

def OutputWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keyLatent : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  keyHeads : KeyWeights s
  outputWeight : OutputWeights s
  normalized : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.one16)

theorem execute (rest : Algebra Word) (s : State Word)
    (prepared : Prepared "candidate_" s)
    (indexed : MemoryAs s local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target 131072 (fun i => bf (tokens i))) :
    ∃ t, Trace (machine rest) limits (slice body 122 106) s t ∧ Result t := by
  let a := relabel names.symm s
  let operand : Prepared "candidate_" a :=
    { input := input_field (by decide +kernel) indexed
      queryProjection := input_field (by decide +kernel) prepared.queryProjection
      queryGain := input_field (by decide +kernel) prepared.queryGain
      queryHeads := input_field (by decide +kernel) prepared.queryHeads
      keyProjection := input_field (by decide +kernel) prepared.keyProjection
      keyGain := input_field (by decide +kernel) prepared.keyGain
      keyHeads := input_field (by decide +kernel) prepared.keyHeads
      outputWeight := input_field (by decide +kernel) prepared.outputWeight }
  let M := base rest
  obtain ⟨b, qb, query⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.QueryRun.candidate M Bool.true a operand
  obtain ⟨t, kb, latent, norm⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun.candidate M Bool.true b
    (keep qb (by decide +kernel) operand.input)
    (keep qb (by decide +kernel) operand.keyProjection)
    (keep qb (by decide +kernel) operand.keyGain)
  have known : Trace (machine rest) former (slice ProjectionBinding.before 80 106) a t := next 80 57 49 qb kb
  have moved := ProjectionBinding.corresponds.transfer_trace (machine rest) limits s t
    known.ran (trace _ _ _ _ (ProjectionBinding.bounded (machine rest)) _ known.safe)
  exact ⟨relabel names t, moved,
    { query := output_field (by decide +kernel) (keep kb (by decide +kernel) query)
      keyLatent := output_field (by decide +kernel) latent
      keyHeads := keep moved (by decide +kernel) prepared.keyHeads
      outputWeight := keep moved (by decide +kernel) prepared.outputWeight
      normalized := output_field (by decide +kernel) norm }⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidateProjection
