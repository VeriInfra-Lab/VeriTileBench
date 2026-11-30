import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalDotBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original54ScoreLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalDotReadback

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf model headLane read_bf canonical_fp32_load score_bf16 indexed_loop memory_preserve
   addressedOriginal54 injOriginal54 workOriginal54 frameOriginal54 AxesOriginal54
   prepareOriginal54 startOriginal54 bodyOriginal54 safePrepareOriginal54 preparedOriginal54
   safeWorkOriginal54 stableAxesOriginal54 splitOriginal54 widthOriginal54_exact original54)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open OriginalDotBinding (names)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem word (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal54 rows cols s) (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 128)
    (left : MemoryAs s "vcat_2" 192 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (right : MemoryAs s "vcat_3" 192 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    (workOriginal54 M 24576 196608 16384 rows cols s 0 axes).val.mem "vbmm" 0 = bf positiveInf16 := by
  let i : TileIndex [rows, cols] := (⟨0, row⟩, ⟨0, col⟩, PUnit.unit)
  change (workOriginal54 M 24576 196608 16384 rows cols s 0 axes).val.mem "vbmm"
    (addressedOriginal54 16384 0 i) = _
  simp only [workOriginal54]
  erw [State.scatter_readback "vbmm" (addressedOriginal54 16384 0) _ _ i
    (injOriginal54 rows cols 16384 0 colsFit)]
  simp only [i, Fin.val_mk, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, canonical_fp32_load]
  apply score_bf16 M (show 0 < 192 by decide)
  · intro l
    have lane := l.isLt
    have address : l.val / 196608 % 2 * 196608 + l.val / 24576 % 8 * 24576 +
        l.val / 192 % 128 * 192 + l.val % 192 = l.val := by omega
    simp only [Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [address, left _ lane, read_bf, Nat.mod_eq_of_lt lane]
  · intro l
    have lane := l.isLt
    have address : l.val * 128 / 196608 % 2 * 196608 + l.val * 128 / 24576 % 8 * 24576 +
        l.val * 128 % 128 * 192 + l.val * 128 / 128 % 192 = l.val := by omega
    simp only [Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [address, right _ lane, read_bf, Nat.mod_eq_of_lt lane]

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : AxesOriginal54 128 128 t
  first : 0 < g → t.mem "vbmm" 0 = bf positiveInf16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm" ∨ 262144 ≤ i → t.mem r i = s.mem r i

attribute [local irreducible] prepareOriginal54 workOriginal54 in
private theorem donor (M : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (left : MemoryAs s "vcat_2" 192 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (right : MemoryAs s "vcat_3" 192 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))))
    (leftFit : 393216 ≤ b "vcat_2") (rightFit : 393216 ≤ b "vcat_3") (outFit : 262144 ≤ b "vbmm") :
    ∃ t, Trace (model M) b original54.surfaceBody s t ∧ t.mem "vbmm" 0 = bf positiveInf16 := by
  let a := prepareOriginal54 M 24576 196608 16384 128 128 s
  have prepare : Trace (model M) b (startOriginal54 24576 196608 16384 128 128) s a.val :=
    ⟨a.property, safePrepareOriginal54 M 24576 196608 16384 128 128 s b⟩
  have same : a.val.mem = s.mem := by
    unfold a prepareOriginal54
    rfl
  have initial : Progress s 0 a.val :=
    ⟨preparedOriginal54 M 24576 196608 16384 128 128 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 16) (known : Progress s g p) :
      ∃ t, Trace (model M) b (bodyOriginal54 24576 196608 16384 128 128)
        (p.setReg "r54_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := workOriginal54 M 24576 196608 16384 128 128 p g known.axes
    have step : Trace (model M) b (bodyOriginal54 24576 196608 16384 128 128)
        (p.setReg "r54_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, safeWorkOriginal54 M 24576 196608 16384 128 128 p g known.axes b
        (by decide) (by decide) live leftFit rightFit outFit rfl rfl rfl⟩
    refine ⟨t.val, step, stableAxesOriginal54 M 24576 196608 16384 128 128 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        exact word M 128 128 p known.axes (by decide) (by decide) (by decide)
          (memory_preserve known.frame (by decide) left) (memory_preserve known.frame (by decide) right)
      · have away (i : TileIndex [128,128]) : 0 ≠ addressedOriginal54 16384 g i := by
          unfold addressedOriginal54
          omega
        exact (frameOriginal54 M 24576 196608 16384 p g known.axes "vbmm" 0
          (Or.inr away)).trans (known.first (by omega))
    · intro r i far
      have away : r ≠ "vbmm" ∨ ∀ j : TileIndex [128,128], i ≠ addressedOriginal54 16384 g j := by
        refine far.imp_right (fun hi j => ?_)
        have row := j.1.isLt
        have col := j.2.1.isLt
        unfold addressedOriginal54
        omega
      exact (frameOriginal54 M 24576 196608 16384 p g known.axes r i away).trans (known.frame r i far)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) b "r54_group" 16
    (bodyOriginal54 24576 196608 16384 128 128) (Progress s) a.val initial advance
  rw [← widthOriginal54_exact, splitOriginal54]
  exact ⟨t, prepare.concat loop, observed.first (by decide)⟩

private theorem relabel_read {names : Renaming} {s : State Word} {r r' : RegionName}
    {n : Nat} {f : Nat → Cell Word} (same : names.regions r = r')
    (data : MemoryAs s r n f) : MemoryAs (relabel names s) r' n f := by
  intro i hi
  rw [← same, relabel_mem]
  exact data i hi

private theorem donor_source :
    original54.surfaceBody =
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 283).take 4) := rfl

theorem execute (M : Algebra Word) (s : State Word)
    (left : MemoryAs s "vcat_4" 192 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (right : MemoryAs s "vcat_5" 192 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) bounds ((Kernels.original.surfaceBody.drop 352).take 4) s t ∧
      t.mem "vbmm_2" 0 = bf positiveInf16 := by
  obtain ⟨t, trace, first⟩ := donor M (relabel names.symm s) (sourceBounds names bounds)
    (relabel_read (by decide +kernel) left) (relabel_read (by decide +kernel) right)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [donor_source] at trace
  obtain ⟨ran, safe⟩ := OriginalDotBinding.bind.transfer (model M) bounds s t trace.ran trace.safe
  have cell := relabel_mem names t "vbmm" 0
  change (relabel names t).mem "vbmm_2" 0 = t.mem "vbmm" 0 at cell
  exact ⟨relabel names t, ⟨ran, safe⟩, cell.trans first⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalDotReadback
