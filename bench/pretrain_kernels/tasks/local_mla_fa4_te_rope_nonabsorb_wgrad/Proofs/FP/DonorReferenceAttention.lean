import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model witnessRest)
open VeriTile.Triton.FP.FA4MLA (nan32)
open local_mla_fa4_te_rope_nonabsorb_fwd
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open OriginalConcatCode
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (backend primitive withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 24000000
attribute [local irreducible] Transfers

private abbrev donor :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.original.surfaceBody
private abbrev donorLimits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_nonabsorb_fwd.SourceLayout.reference

private def ports : List RegionName :=
  ["out", "vadd_6", "vbmm_2", "vbmm_3", "vcat_2", "vcat_3", "vcat_4", "vcat_5",
    "vmasked_fill", "vmm_1", "vmm_3", "vmm_4", "vmul_25", "vsoftmax", "vto_copy_24",
    "vto_copy_25", "vto_copy_6"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    donorLimits r = limits r := by
  have checked : ports.all (fun p => decide (donorLimits p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem concat_cap (M : Algebra Word) :
    Transfers M donorLimits limits ((donor.drop 342).take 14) := by
  prove_bound_transfer capacity

private theorem logits_cap (M : Algebra Word) :
    Transfers M donorLimits limits ((donor.drop 356).take 26) := by
  prove_bound_transfer capacity

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M donorLimits code s t) (readonly : code.all (avoids r) = Bool.true)
    (known : MemoryAs s r n word) :
    MemoryAs t r n word :=
  fun i hi => (preserved M r i code readonly s t ran.ran).trans (known i hi)

attribute [local irreducible] Query.evaluate Key.evaluate in
theorem execute (rest : Algebra Word) (s : State Word) (data : ReferenceRotation.Result s) :
    ∃ t, Trace (model (witnessRest rest)) limits ((body.drop 342).take 40) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let P := witnessRest rest
  let M := model P
  let a := (Query.evaluate P 393216 s).val
  let b := (Key.evaluate P 393216 a).val
  have query : Trace M donorLimits ((donor.drop 342).take 5) s a :=
    Query.source ▸ Query.trace P 393216 s donorLimits (Nat.le_refl _) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have key : Trace M donorLimits ((donor.drop 347).take 5) a b :=
    Key.source ▸ Key.trace P 393216 a donorLimits (Nat.le_refl _) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have q := OriginalConcatWords.query P 393216 s (by decide) data.projected.query data.query
  have k := OriginalConcatWords.key P 393216 a (by decide)
    (keep query (by decide +kernel) data.projected.keyValue) (keep query (by decide +kernel) data.key)
  obtain ⟨c, dot, inf⟩ := OriginalDotReadback.execute P b (keep key (by decide +kernel) q) k
  have attended := query.concat (key.concat dot)
  obtain ⟨d, logits, nan⟩ := OriginalLogitRun.execute rest c inf
    (keep attended (by decide +kernel) data.projected.mask)
  have transport {x y : State Word} {code : List ComputeStmt} (ran : Trace M donorLimits code x y)
      (safe : Transfers M donorLimits limits code) : Trace M limits code x y :=
    ⟨ran.ran, trace M donorLimits limits code safe x ran.safe⟩
  have binding : (donor.drop 342).take 14 ++ (donor.drop 356).take 26 =
      (body.drop 342).take 40 := rfl
  exact ⟨d, binding ▸ (transport attended (concat_cap M)).concat
    (transport logits (logits_cap M)), nan 0 (by decide)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceAttention
