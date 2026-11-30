import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalMask

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (primitive backend withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 30000000
attribute [local irreducible] Transfers

private abbrev body := SourceLayout.reference
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev maskDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev names := ReferenceProjectionSource.names

private def prefixPorts : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6",
    "vadd", "vadd_1", "vmul", "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5", "vmul_6",
    "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6"]

private theorem prefix_capacity (r : RegionName) (used : r ∈ prefixPorts) :
    bounds r = limits r := by
  have checked : prefixPorts.all (fun p => decide (bounds p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem prefix_head (M : Algebra Word) : Transfers M bounds limits (donor.take 50) := by
  prove_bound_transfer prefix_capacity

private theorem prefix_tail (M : Algebra Word) :
    Transfers M bounds limits ((donor.drop 50).take 30) := by
  prove_bound_transfer prefix_capacity

private theorem initial_program :
    (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++
      original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++
      original8.surfaceBody ++ original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++
      original12.surfaceBody ++ original13.surfaceBody ++ original14.surfaceBody ++ original15.surfaceBody) =
      donor.take 80 := rfl

private theorem mask_capacity (r : RegionName) (used : r ∈ (["vtriu", "vmasked_fill"] : List RegionName)) :
    ProjectionPrelude.bounds r = bounds r := by
  have checked : (["vtriu", "vmasked_fill"] : List RegionName).all
      (fun p => decide (ProjectionPrelude.bounds p = bounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem mask_transfer (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds bounds ((maskDonor.drop 80).take 9) := by
  prove_bound_transfer mask_capacity

private theorem mask_program : (maskDonor.drop 80).take 9 = (donor.drop 80).take 9 := rfl

private theorem projection_program :
    ((donor.drop 80).take 9) ++ (original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody ++
      original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++
      original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody ++ original28.surfaceBody ++
      original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++
      original33.surfaceBody ++ original34.surfaceBody ++ original35.surfaceBody ++ original36.surfaceBody ++
      original37.surfaceBody) = (donor.drop 80).take 123 := rfl

private theorem keep {M : Algebra Word} {s t : State Word} {b : RegionName → Nat}
    {code : List ComputeStmt} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M b code s t) (checked : code.all (avoids r) = Bool.true) (known : MemoryAs s r n f) :
    MemoryAs t r n f :=
  fun i inside => (preserved M r i code checked s t ran.ran).trans (known i inside)

#axiomsClean prefix_capacity
#axiomsClean prefix_head
#axiomsClean prefix_tail
#axiomsClean initial_program
#axiomsClean mask_capacity
#axiomsClean mask_transfer
#axiomsClean mask_program
#axiomsClean projection_program
#axiomsClean keep

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s) :
    ∃ t, Trace (backend (withKeyWidth rest)) limits (body.take 272) s t ∧
      ReferenceRotation.Projected t ∧ OriginalTrigRun.Values t := by
  let profile := AngleWords.profile (withKeyWidth (withSincos rest))
  let M := backend (withKeyWidth rest)
  have ready := projection_fits witness_fits
  obtain ⟨a, ra, token, qg, kg, qw, kw, hw, ow, q, _⟩ :=
    original_projection_chunk0 profile bounds ready s input.tokens input.queryProjection
      input.queryGain input.queryHeads input.keyProjection input.keyGain input.keyHeads input.outputWeights
  obtain ⟨b, rb, token, q, qg, qw, kw, kg, hw, ow, _⟩ :=
    original_projection_chunk1 profile bounds ready a token qg kg qw kw hw ow q
  have donorPrefix : Trace M bounds (donor.take 80) s b := by
    rw [← initial_program]
    simpa only [List.append_assoc] using ra.concat rb
  have safePrefix : Transfers M bounds limits (donor.take 80) := by
    rw [List.take_add (l := donor) (i := 50) (j := 30)]
    exact append (prefix_head M) (prefix_tail M)
  have initial : Trace M limits (body.take 80) s b :=
    SourceLayout.reference_parameters ▸
      ⟨donorPrefix.ran, trace M bounds limits _ safePrefix s donorPrefix.safe⟩
  obtain ⟨c, angles, trig⟩ := ReferenceAngles.execute (withKeyWidth rest) b
  let start := relabel names.symm c
  obtain ⟨m, rm, mask, _⟩ := OriginalMask.execute profile start
  rw [AngleWords.width_profile (withSincos rest)] at rm
  have first : Trace M bounds ((donor.drop 80).take 9) start m := by
    rw [← mask_program]
    exact ⟨rm.ran, trace M ProjectionPrelude.bounds bounds _ (mask_transfer M) start rm.safe⟩
  obtain ⟨qstate, rq, tk, mask, query, key, gain, heads, weights⟩ :=
    original_chunk2 profile bounds witness_fits m
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) token)))
      mask
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) q)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) qg)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) qw)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) kw)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) kg)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) hw)))
      (keep first (by decide +kernel) (source_memory (by decide +kernel) (keep angles (by decide +kernel) ow)))
  obtain ⟨done, rd, mask, query, latent, keyValue, output⟩ :=
    original_chunk3 profile bounds witness_fits qstate tk mask query key gain heads weights
  have ran : Trace M bounds ((donor.drop 80).take 123) start done := by
    rw [← projection_program]
    simpa only [List.append_assoc] using first.concat (rq.concat rd)
  have later := ReferenceProjectionSource.transport M c done ran
  have at149 : Trace M limits (body.take 149) s c :=
    (List.take_add (l := body) (i := 80) (j := 69)).symm ▸ initial.concat angles
  have all : Trace M limits (body.take 272) s (relabel names done) :=
    (List.take_add (l := body) (i := 149) (j := 123)).symm ▸ at149.concat later
  exact ⟨relabel names done, all,
    ⟨target_memory (by decide +kernel) mask, target_memory (by decide +kernel) query,
     target_memory (by decide +kernel) latent, target_memory (by decide +kernel) keyValue,
     target_memory (by decide +kernel) output⟩,
    ⟨keep later (by decide +kernel) trig.cos, keep later (by decide +kernel) trig.sin⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceProjection

