import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceHeadDotWord

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf model indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_triton_router_cast.SourceGraph.Graph (values)
open ReferenceHeadDot (Axes axesCode axes_ready code groupCode group_run group_safe keep_axes
  partition prepare prepare_safe source)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices values

private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev limits := WitnessBounds.bounds
private def address {m n : Nat} (g : Nat) (i : TileIndex [m, n]) :=
  g * 24576 + i.1.val * 128 + i.2.1.val

private theorem address_injective (m n g : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem first_word (M : Algebra Word) (m n : Nat) (s : State Word)
    (axes : Axes m n s) (row : 0 < m) (col : 0 < n) (colsFit : n ≤ 128)
    (known : s.mem "vmul_20" 0 = nan) :
    (group_run M m n s 0 axes).val.mem "vbmm_4" 0 = nan := by
  let i : TileIndex [m, n] := (⟨0, row⟩, ⟨0, col⟩, PUnit.unit)
  change (group_run M m n s 0 axes).val.mem "vbmm_4" (address 0 i) = nan
  simp only [group_run]
  erw [State.scatter_readback "vbmm_4" (address 0) _ _ i (address_injective m n 0 colsFit)]
  try dsimp only
  apply local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot.from_right M _ _ i ⟨0, by decide⟩
  dsimp only [i]
  change (s.mem "vmul_20" 0).read .bf16 = _
  rw [known, read_bf]

private theorem frame (M : Algebra Word) (m n : Nat) (s : State Word) (g : Nat)
    (axes : Axes m n s) (r : RegionName)
    (outside : r ≠ "vbmm_4" ∨ ∀ j : TileIndex [m, n], 0 ≠ address g j) :
    (group_run M m n s g axes).val.mem r 0 = s.mem r 0 := by
  simp only [group_run]
  exact State.scatter_frame "vbmm_4" (address g) _ _ r 0
    (outside.imp_right (fun h j _ => h j)) _

private structure Progress (g : Nat) (s : State Word) : Prop where
  axes : Axes 192 128 s
  read : s.mem "vmul_20" 0 = nan
  result : g > 0 → s.mem "vbmm_4" 0 = nan

attribute [local irreducible] group_run in
private theorem advance (M : Algebra Word) (g : Nat) (s : State Word) (live : g < 16)
    (known : Progress g s) :
    ∃ t, Trace (model M) limits (groupCode 192 128) (s.setReg "r67_group" .nat [] (fun _ => g)) t ∧
      Progress (g + 1) t := by
  let t := group_run M 192 128 s g known.axes
  refine ⟨t.val, ⟨t.property, group_safe M 192 128 s g known.axes limits
    (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    keep_axes M 192 128 s g known.axes, ?_, ?_⟩
  · exact (frame M 192 128 s g known.axes "vmul_20" (Or.inl (by decide))).trans known.read
  · intro _
    by_cases initial : g = 0
    · subst g
      exact first_word M 192 128 s known.axes (by decide) (by decide) (by decide) known.read
    · have disjoint (i : TileIndex [192, 128]) : 0 ≠ address g i := by unfold address; omega
      exact (frame M 192 128 s g known.axes "vbmm_4" (Or.inr disjoint)).trans (known.result (by omega))

attribute [local irreducible] prepare group_run Kernels.original in
theorem execute (M : Algebra Word) (s : State Word) (known : s.mem "vmul_20" 0 = nan) :
    ∃ t, Trace (model M) limits (Kernels.original.surfaceBody.drop 359 |>.take 4) s t ∧
      t.mem "vbmm_4" 0 = nan := by
  let a := prepare M 192 128 s
  have start : Trace (model M) limits (axesCode 192 128) s a.val :=
    ⟨a.property, prepare_safe M 192 128 s limits⟩
  have input : a.val.mem "vmul_20" 0 = nan :=
    (preserved (model M) "vmul_20" 0 _ (by decide +kernel) s a.val a.property).trans known
  obtain ⟨t, tail, words⟩ := indexed_loop (model M) limits "r67_group" 16 (groupCode 192 128)
    Progress a.val ⟨axes_ready M 192 128 s, input, fun impossible => (Nat.lt_irrefl 0 impossible).elim⟩ (advance M)
  have ran : Trace (model M) limits (code 192 128).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran source, words.result (by decide)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceHeadDotWord
