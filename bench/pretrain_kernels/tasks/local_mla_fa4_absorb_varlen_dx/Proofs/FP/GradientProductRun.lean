import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientProductCapacity
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs arithmetic fp indexed_loop canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open CandidateScoreWiden (Segment width)
open GradientProducts
open GradientProductCapacity (Fits fits)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

def leftOffset (seg : Segment) (p : Product) (g row lane : Nat) : Nat :=
  let n := width seg
  let k := depth seg p
  let pitch := leftSize seg p
  let atIndex := g % 8 * pitch + row * k + lane
  match p with
  | .response | .query =>
      atIndex / pitch % 8 * pitch + atIndex / k % n * k + atIndex % k
  | .key | .value =>
      atIndex / pitch % 8 * pitch + atIndex % n * n + atIndex / n % n

def rightOffset (seg : Segment) (p : Product) (g col lane : Nat) : Nat :=
  let n := width seg
  match p with
  | .response =>
      let pitch := leftSize seg .response
      let k := depth seg .response
      let atIndex := g % 8 * pitch + lane * n + col
      atIndex / pitch % 8 * pitch + atIndex % n * k + atIndex / n % k
  | .query | .key | .value =>
      let c := columns seg p
      let pitch := rightSize seg p
      let atIndex := g % 8 * pitch + lane * c + col
      atIndex / pitch % 8 * pitch + atIndex / c % n * c + atIndex % c

theorem left_bound (seg : Segment) (p : Product) (g row lane : Nat) :
    leftOffset seg p g row lane < 8 * leftSize seg p := by
  cases seg <;> cases p <;> simp only [leftOffset, leftSize, width, depth] <;> omega

theorem right_bound (seg : Segment) (p : Product) (g col lane : Nat) :
    rightOffset seg p g col lane < 8 * rightSize seg p := by
  cases seg <;> cases p <;> simp only [rightOffset, rightSize, leftSize, width, columns, depth] <;> omega

#axiomsClean left_bound
#axiomsClean right_bound

private def lhs (seg : Segment) (p : Product) (g : Nat) (s : State Word) :
    Values Word .real [width seg, depth seg p] :=
  fun i => (s.mem (left seg p) (leftOffset seg p g i.1.val i.2.1.val)).read .real

private def rhs (seg : Segment) (p : Product) (g : Nat) (s : State Word) :
    Values Word .real [depth seg p, columns seg p] :=
  fun i => (s.mem (right seg p) (rightOffset seg p g i.2.1.val i.1.val)).read .real

def TermsZero (seg : Segment) (p : Product) (s : State Word) : Prop :=
  ∀ g : Fin 8, ∀ row : Fin (width seg), ∀ col : Fin (columns seg p), ∀ lane : Fin (depth seg p),
    IsZero (FP.mul .ieeeValue
      ((s.mem (left seg p) (leftOffset seg p g.val row.val lane.val)).read .real).f32
      ((s.mem (right seg p) (rightOffset seg p g.val col.val lane.val)).read .real).f32)

abbrev Output (seg : Segment) (p : Product) (s : State Word) :=
  MemoryAs s (result seg p) (8 * area seg p) (fun _ => fp zero32)

private theorem word_at (rest : Algebra Word) (seg : Segment) (p : Product) (g : Fin 8)
    (s : State Word) (axes : Axes seg p (width seg) (columns seg p) s)
    (i : TileIndex [width seg, columns seg p]) :
    (group_run rest seg p (width seg) (columns seg p) s g.val axes).val.mem (result seg p)
        (address seg p g.val i) =
      Cell.mk .real (values (scalar (arithmetic (primitive rest))) .fp32 .fp32 []
        (lhs seg p g.val s) (rhs seg p g.val s) i) := by
  have sameCast (w : Word) : (backend rest).cast (some .fp32) .real .real w = w := rfl
  cases p
  all_goals
    simp only [group_run, sameCast]
    erw [State.scatter_readback _ (address seg _ g.val) _ _ i
      (address_injective seg _ _ _ g.val (Nat.le_refl _))]
    try rfl

#axiomsClean word_at

attribute [local irreducible] group_run in
private theorem write_zero (rest : Algebra Word) (seg : Segment) (p : Product) (g : Fin 8)
    (s : State Word) (axes : Axes seg p (width seg) (columns seg p) s) (data : TermsZero seg p s)
    (i : TileIndex [width seg, columns seg p]) :
    (group_run rest seg p (width seg) (columns seg p) s g.val axes).val.mem (result seg p)
      (address seg p g.val i) = fp zero32 := by
  rw [word_at]
  exact congrArg (Cell.mk .real)
    (GradientZeroWords.dot (primitive rest) (lhs seg p g.val s) (rhs seg p g.val s) i (data g i.1 i.2.1))

#axiomsClean write_zero

private structure Progress (seg : Segment) (p : Product) (s : State Word) (g : Nat)
    (t : State Word) : Prop where
  axes : Axes seg p (width seg) (columns seg p) t
  words : ∀ i, i < g * area seg p → t.mem (result seg p) i = fp zero32
  memory : ∀ r i, r ≠ result seg p → t.mem r i = s.mem r i

private theorem keep_terms {seg : Segment} {p : Product} {s t : State Word}
    (data : TermsZero seg p s) (memory : ∀ r i, r ≠ result seg p → t.mem r i = s.mem r i) :
    TermsZero seg p t := by
  intro g row col lane
  rw [memory (left seg p) _ (by cases seg <;> cases p <;> decide +kernel),
    memory (right seg p) _ (by cases seg <;> cases p <;> decide +kernel)]
  exact data g row col lane

attribute [local irreducible] prepare group_run in
private theorem advance (rest : Algebra Word) (seg : Segment) (p : Product) (g : Nat) (s t : State Word)
    (live : g < 8) (prev : Progress seg p s g t) (data : TermsZero seg p s) (fits : Fits seg p) :
    ∃ u, Trace (backend rest) limits (groupCode seg p (width seg) (columns seg p))
      (t.setReg "r123_group" .nat [] (fun _ => g)) u ∧ Progress seg p s (g + 1) u := by
  let w := width seg
  let c := columns seg p
  let a := group_run rest seg p w c t g prev.axes
  have trace : Trace (backend rest) limits (groupCode seg p w c)
      (t.setReg "r123_group" .nat [] (fun _ => g)) a.val :=
    ⟨a.property, group_safe rest seg p w c t g prev.axes limits (Nat.le_refl _) (Nat.le_refl _) live
      fits.left fits.right fits.output⟩
  refine ⟨a.val, trace, keep_axes rest seg p w c t g prev.axes, ?_, ?_⟩
  · intro i inside
    by_cases old : i < g * area seg p
    · have outside (j : TileIndex [w, c]) : i ≠ address seg p g j := by unfold address; omega
      exact (frame rest seg p t g prev.axes _ i (.inr outside)).trans (prev.words i old)
    · have lower : g * area seg p ≤ i := Nat.le_of_not_gt old
      have tail : i - g * area seg p < area seg p := by
        rw [Nat.add_mul, Nat.one_mul] at inside
        omega
      have positive : 0 < c := by cases seg <;> cases p <;> decide
      let cell : TileIndex [w, c] :=
        (⟨(i - g * area seg p) / (c), (Nat.div_lt_iff_lt_mul positive).2 tail⟩,
         ⟨(i - g * area seg p) % (c), Nat.mod_lt _ positive⟩, PUnit.unit)
      have loc : address seg p g cell = i := by
        change g * area seg p + (i - g * area seg p) / (c) * (c) +
          (i - g * area seg p) % (c) = i
        have decompose := Nat.mod_add_div (i - g * area seg p) (c)
        rw [Nat.mul_comm (c) _] at decompose
        omega
      rw [← loc]
      exact write_zero rest seg p ⟨g, live⟩ t prev.axes (keep_terms data prev.memory) cell
  · intro r i outside
    exact (frame rest seg p t g prev.axes r i (.inl outside)).trans (prev.memory r i outside)

attribute [local irreducible] group_run relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (p : Product) (s : State Word)
    (data : TermsZero seg p s) :
    ∃ t, Trace (backend rest) limits (chunk seg p) s t ∧ Output seg p t := by
  let ren := names seg p
  let seed := relabel ren.symm s
  let w := width seg
  let c := columns seg p
  let prepared := prepare rest seg p w c seed
  have first : Trace (backend rest) limits (axesCode seg p w c) seed prepared.val :=
    ⟨prepared.property, prepare_safe rest seg p w c seed limits⟩
  have fixed : ren.symm.regions = Equiv.refl RegionName := rfl
  have memory : ∀ r i, seed.mem r i = s.mem r i := by
    intro r i
    have cell := relabel_mem ren.symm s r i
    rw [fixed] at cell
    exact cell
  have init : Progress seg p seed 0 prepared.val := ⟨axes_ready rest seg p w c seed,
    fun i live => False.elim (Nat.not_lt_zero i (by simpa using live)),
    by intro r i _; cases p <;> rfl⟩
  have seedData := keep_terms data (fun r i _ => memory r i)
  obtain ⟨t, loop, out⟩ := indexed_loop (backend rest) limits "r123_group" 8 (groupCode seg p w c)
    (Progress seg p seed) prepared.val init
    (fun g u live prev => advance rest seg p g seed u live prev seedData (fits seg p))
  have ran : Trace (backend rest) limits (code seg p w c).surfaceBody seed t := by
    rw [partition]
    exact first.concat loop
  have caps : sourceBounds ren limits = limits := rfl
  refine ⟨relabel ren t, (source seg p).transfer_trace (backend rest) limits s t ran.ran (caps.symm ▸ ran.safe), ?_⟩
  intro i live
  exact (relabel_mem ren t (result seg p) i).trans (out.words i live)

#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductRun
