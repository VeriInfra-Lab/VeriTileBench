import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceLogitWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceLogits

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private abbrev atStep (i n : Nat) := (Kernels.original.surfaceBody.drop i).take n
private abbrev MaskWord (s : State Word) := s.mem "vwhere" 55296 = bf FP.PermutePair.plus16 ∨ s.mem "vwhere" 55296 = bf FP.FA4MLA.mask16

private theorem carry_mask {s t : State Word}
    (same : t.mem "vwhere" 55296 = s.mem "vwhere" 55296) (input : MaskWord s) : MaskWord t := by
  unfold MaskWord at *
  rwa [same]

private theorem scale_step (m : Algebra Word) (s : State Word) (n : Nat) (b : RegionName → Nat)
    (read : 663552 ≤ b "vbmm") (fit : n ≤ 663552) (out : n ≤ b "vmul_21") (live : 55296 < n)
    (score : s.mem "vbmm" 55296 = bf positiveInf16) (mask : MaskWord s) :
    ∃ t, Trace (model m) b (Scale.code n).surfaceBody s t ∧ t.mem "vmul_21" 55296 = bf positiveInf16 ∧ MaskWord t := by
  refine ⟨(Scale.evaluate m n s).val, ⟨(Scale.evaluate m n s).property, Scale.safe m n s b read fit out⟩,
    scale m n s live score, carry_mask (s := s) ?_ mask⟩
  exact Scale.frame m n s "vwhere" 55296 (Or.inl (by decide))

private theorem mask_step (m : Algebra Word) (s : State Word) (n : Nat) (b : RegionName → Nat)
    (read : 663552 ≤ b "vmul_21") (bias : 82944 ≤ b "vwhere") (fit : n ≤ 663552) (out : n ≤ b "vadd_6") (live : 55296 < n)
    (score : s.mem "vmul_21" 55296 = bf positiveInf16) (mask : MaskWord s) :
    ∃ t, Trace (model m) b (Mask.code n).surfaceBody s t ∧ t.mem "vadd_6" 55296 = bf positiveInf16 :=
  ⟨(Mask.evaluate m n s).val, ⟨(Mask.evaluate m n s).property, Mask.safe m n s b read bias fit out⟩, add_mask m n s live score mask⟩

private theorem widen_step (m : Algebra Word) (s : State Word) (n : Nat) (b : RegionName → Nat)
    (read : 663552 ≤ b "vadd_6") (fit : n ≤ 663552) (out : n ≤ b "vto_copy_22") (live : 55296 + 288 ≤ n)
    (peak : s.mem "vadd_6" 55296 = bf positiveInf16) :
    ∃ t, Trace (model m) b (Widen.code n).surfaceBody s t ∧ t.mem "vto_copy_22" 55296 = fp positiveInfinity ∧
      (∀ i < 288, ∃ x, t.mem "vto_copy_22" (55296+i) = fp x) :=
  ⟨(Widen.evaluate m n s).val, ⟨(Widen.evaluate m n s).property, Widen.safe m n s b read fit out⟩,
    widened_peak m n s (by omega) peak, widened_words m n s live⟩

private theorem distribute (rest : Algebra Word) (s : State Word) (n : Nat) (b : RegionName → Nat)
    (read : 663552 ≤ b "vto_copy_22") (fit : n ≤ 663552) (out : n ≤ b "vsoftmax") (live : 55296 + 288 ≤ n)
    (words : ∀ i < 288, ∃ x, s.mem "vto_copy_22" (55296+i) = fp x)
    (peak : s.mem "vto_copy_22" 55296 = fp positiveInfinity) :
    ∃ t, Trace (model (witnessRest rest)) b (Softmax.code n).surfaceBody s t ∧
       (∀ i < 288, t.mem "vsoftmax" (55296+i) = fp nan32) :=
  ⟨(Softmax.evaluate (witnessRest rest) n s).val,
    ⟨(Softmax.evaluate (witnessRest rest) n s).property, Softmax.safe (witnessRest rest) n s b read fit out⟩,
    softmax rest n s live words peak⟩

theorem execute (rest : Algebra Word) (s : State Word) (score : s.mem "vbmm" 55296 = bf positiveInf16) (mask : MaskWord s) :
    ∃ t, Trace (model (witnessRest rest)) limits (atStep 384 26) s t ∧
      (∀ i < 288, t.mem "vsoftmax" (55296+i) = fp nan32) := by
  let m := witnessRest rest
  obtain ⟨a,scaled,inf,masks⟩ := scale_step m s 663552 limits (by decide +kernel) (by decide) (by decide +kernel) (by decide) score mask
  obtain ⟨b,biased,word⟩ := mask_step m a 663552 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) inf masks
  obtain ⟨c,widened,peak,words⟩ := widen_step m b 663552 limits (by decide +kernel) (by decide) (by decide +kernel) (by decide) word
  obtain ⟨t,distribution,result⟩ := distribute rest c 663552 limits (by decide +kernel) (by decide) (by decide +kernel) (by decide) words peak
  exact ⟨t,pin ((pin scaled Scale.source).concat ((pin biased Mask.source).concat ((pin widened Widen.source).concat (pin distribution Softmax.source)))) (by rfl),result⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceLogits
