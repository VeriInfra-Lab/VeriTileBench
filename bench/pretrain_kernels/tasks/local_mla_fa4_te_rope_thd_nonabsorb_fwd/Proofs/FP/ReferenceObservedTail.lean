import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceHeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceObservedTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model headLane oldCausalWord nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody

private def ports : List RegionName :=
  ["out", "vadd_5", "vadd_7", "vbmm_2", "vbmm_3", "vcat_5", "vcat_6", "vcat_7", "vcat_8",
   "vmm_1", "vmm_3", "vmm_4", "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_25", "vsoftmax",
   "vsub_4", "vto_copy_17", "vto_copy_18", "vto_copy_24", "vto_copy_25", "vto_copy_6", "vwhere"]

private theorem capacity (r : RegionName) (h : r ∈ ports) : oldBounds r = bounds r := by
  have allFit : ports.all (fun p => decide (oldBounds p = bounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFit r h)

private theorem rotate_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldBody shifted).drop 309 |>.take 35) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem concat_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldBody shifted).drop 379 |>.take 10) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem score_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldBody shifted).drop 389 |>.take 4) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem logits_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldBody shifted).drop 393 |>.take 26) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem value_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldBody shifted).drop 419 |>.take 21) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem change_bounds {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (transfers : Transfers M oldBounds bounds code) (ran : Trace M oldBounds code s t) :
    Trace M bounds code s t :=
  ⟨ran.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds bounds code transfers s ran.safe⟩

theorem query_rotation (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds
      ((SourceLayout.referenceBody shifted).drop 309 |>.take 35) s t ∧
      ZeroMemory t "vcat_5" 64 := by
  obtain ⟨t, ran, words, _⟩ := ReferenceRotationRun.Query.execute rest shifted s
    query cosine sine cosWords sinWords cosFinite sinFinite
  exact ⟨t, pin (change_bounds (rotate_capacity shifted) ran)
    (SourceLayout.reference_query_rotation shifted), words⟩

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {n : Nat} {code : List ComputeStmt} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i h => (preserved M r i code readonly s t ran.ran).trans (data i h)

private theorem partition (shifted : Bool) :
    ((oldBody shifted).drop 379).take 10 ++ (((oldBody shifted).drop 389).take 4 ++
      (((oldBody shifted).drop 393).take 26 ++ ((oldBody shifted).drop 419).take 21)) =
      ((SourceLayout.referenceBody shifted).drop 379).take 61 := by
  cases shifted <;> rfl

theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "vmm_3" 262144 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (qRotated : ZeroMemory s "vcat_5" 64) (kRotated : ZeroMemory s "vcat_6" 64)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i)))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds
      ((SourceLayout.referenceBody shifted).drop 379 |>.take 61) s t ∧ t.mem "out" 0 = bf nan16 := by
  let M := TrigonometricProfile.primitive rest
  let base := AngleWords.profile (TrigonometricProfile.withSincos rest)
  obtain ⟨a, ra, q, k⟩ := ReferenceHeadConcat.execute M shifted s query
    (fun i hi => keys i (by omega)) qRotated kRotated
  have concatenated := change_bounds (concat_capacity shifted) ra
  obtain ⟨b, rb, score⟩ := ReferenceScore.execute M shifted a oldBounds q k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have scored := change_bounds (score_capacity shifted) rb
  obtain ⟨c, rc, probabilities⟩ := ReferenceLogits.execute base shifted b score
    (keep (concatenated.concat scored) (by cases shifted <;> decide +kernel) mask)
  have normalized := change_bounds (logits_capacity shifted) rc
  have beforeValue := concatenated.concat (scored.concat normalized)
  obtain ⟨t, rt, word⟩ := ReferenceValue.execute M shifted c (probabilities 0 (by decide))
    (keep beforeValue (by cases shifted <;> decide +kernel) keys)
    (keep beforeValue (by cases shifted <;> decide +kernel) weight)
  have projected := change_bounds (value_capacity shifted) rt
  exact ⟨t, pin (concatenated.concat (scored.concat (normalized.concat projected)))
    (partition shifted), word⟩

#axiomsClean capacity
#axiomsClean rotate_capacity
#axiomsClean concat_capacity
#axiomsClean score_capacity
#axiomsClean logits_capacity
#axiomsClean value_capacity
#axiomsClean change_bounds
#axiomsClean query_rotation
#axiomsClean keep
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceObservedTail
