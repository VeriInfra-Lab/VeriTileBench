import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalLogitsBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalLogitWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open BufferBounds (bounds)
open OriginalLogitsBinding (names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev limits := sourceBounds names bounds
private abbrev profile (rest : Algebra Word) := witnessRest rest

private theorem bind {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {a c : List ComputeStmt}
    (ran : Trace M b a s t) (same : a = c) : Trace M b c s t := same ▸ ran

attribute [local irreducible] runOriginal55 in
private theorem scale_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144) (positive : 0 < rows) (data : s.mem "vbmm" 0 = bf positiveInf16) :
    ∃ t, Trace (model (profile rest)) limits (widthOriginal55 rows).surfaceBody s t ∧
      t.mem "vmul_19" 0 = bf positiveInf16 := by
  let M := profile rest
  let a := runOriginal55 M rows s
  have cap := fit.trans (by decide +kernel : 262144 ≤ limits "vmul_19")
  exact ⟨a.val, ⟨a.property, safeOriginal55 M rows s limits (by decide +kernel) fit cap⟩,
    OriginalLogitWords.scale M rows s positive data⟩

attribute [local irreducible] runOriginal56 in
private theorem mask_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144) (positive : 0 < rows) (data : s.mem "vmul_19" 0 = bf positiveInf16)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (model (profile rest)) limits (widthOriginal56 rows).surfaceBody s t ∧
      t.mem "vadd_6" 0 = bf positiveInf16 := by
  let M := profile rest
  let a := runOriginal56 M rows s
  have cap := fit.trans (by decide +kernel : 262144 ≤ limits "vadd_6")
  exact ⟨a.val, ⟨a.property, safeOriginal56 M rows s limits (by decide +kernel)
      (by decide +kernel) fit cap⟩, OriginalLogitWords.add_mask M rows s positive data mask⟩

attribute [local irreducible] runOriginal57 in
private theorem widen_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144) (complete : 128 ≤ rows)
    (data : s.mem "vadd_6" 0 = bf positiveInf16) :
    ∃ t, Trace (model (profile rest)) limits (widthOriginal57 rows).surfaceBody s t ∧
      (∀ i < 128, ∃ x, t.mem "vto_copy_20" i = fp x) ∧ t.mem "vto_copy_20" 0 = fp positiveInfinity := by
  let M := profile rest
  let a := runOriginal57 M rows s
  have cap := fit.trans (by decide +kernel : 262144 ≤ limits "vto_copy_20")
  exact ⟨a.val, ⟨a.property, safeOriginal57 M rows s limits (by decide +kernel) fit cap⟩,
    OriginalLogitWords.widened_words M rows s complete,
    OriginalLogitWords.widened_peak M rows s (by omega) data⟩

attribute [local irreducible] runOriginal58 in
private theorem softmax_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144) (complete : 128 ≤ rows)
    (data : ∀ i < 128, ∃ x, s.mem "vto_copy_20" i = fp x) (peak : s.mem "vto_copy_20" 0 = fp positiveInfinity) :
    ∃ t, Trace (model (profile rest)) limits (widthOriginal58 rows).surfaceBody s t ∧
      MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let M := profile rest
  let a := runOriginal58 M rows s
  have cap := fit.trans (by decide +kernel : 262144 ≤ limits "vsoftmax")
  exact ⟨a.val, ⟨a.property, safeOriginal58 M rows s limits (by decide +kernel) fit cap⟩,
    OriginalLogitWords.softmax rest rows s complete data peak⟩

private theorem donor_source :
    original55.surfaceBody ++ (original56.surfaceBody ++ (original57.surfaceBody ++
      original58.surfaceBody)) =
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 287).take 26) := rfl

private theorem donor (rest : Algebra Word) (s : State Word)
    (data : s.mem "vbmm" 0 = bf positiveInf16)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (model (profile rest)) limits
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 287).take 26) s t ∧
      MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  obtain ⟨a, aa, scaled⟩ := scale_at rest s 262144 (Nat.le_refl _) (by decide) data
  have ar := bind aa (congrArg ComputeKernel.surfaceBody widthOriginal55_exact)
  have maskAvailable : MemoryAs a "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
    intro i hi
    have readonly : original55.surfaceBody.all
        (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "vmasked_fill") =
        Bool.true := by decide +kernel
    exact (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved
      (model (profile rest)) "vmasked_fill" i _ readonly s a ar.ran).trans (mask i hi)
  obtain ⟨b, bb, masked⟩ := mask_at rest a 262144 (Nat.le_refl _) (by decide) scaled maskAvailable
  obtain ⟨c, cc, words, peak⟩ := widen_at rest b 262144 (Nat.le_refl _) (by decide) masked
  obtain ⟨t, tt, observed⟩ := softmax_at rest c 262144 (Nat.le_refl _) (by decide) words peak
  have br := bind bb (congrArg ComputeKernel.surfaceBody widthOriginal56_exact)
  have cr := bind cc (congrArg ComputeKernel.surfaceBody widthOriginal57_exact)
  have tr := bind tt (congrArg ComputeKernel.surfaceBody widthOriginal58_exact)
  exact ⟨t, bind (ar.concat (br.concat (cr.concat tr))) donor_source, observed⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (data : s.mem "vbmm_2" 0 = bf positiveInf16)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (model (profile rest)) bounds ((Kernels.original.surfaceBody.drop 356).take 26) s t ∧
      MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let M := model (profile rest)
  have mem0 := relabel_mem names.symm s "vbmm_2" 0
  change (relabel names.symm s).mem "vbmm" 0 = s.mem "vbmm_2" 0 at mem0
  have maskInput : MemoryAs (relabel names.symm s) "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
    intro i hi
    have cell := relabel_mem names.symm s "vmasked_fill" i
    change (relabel names.symm s).mem "vmasked_fill" i = s.mem "vmasked_fill" i at cell
    exact cell.trans (mask i hi)
  obtain ⟨t, ran, seen⟩ := donor rest (relabel names.symm s) (mem0.trans data) maskInput
  obtain ⟨executed, safe⟩ := OriginalLogitsBinding.bind.transfer M bounds s t ran.ran ran.safe
  refine ⟨relabel names t, ⟨executed, safe⟩, ?_⟩
  intro i hi
  have cell := relabel_mem names t "vsoftmax" i
  change (relabel names t).mem "vsoftmax" i = t.mem "vsoftmax" i at cell
  exact cell.trans (seen i hi)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitRun
