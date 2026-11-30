import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateWideScoreRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs arithmetic fp read_fp scoreWord indexed_loop canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open CandidateScoreWiden (Segment width size dest Widened)
open CandidateWideScore
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

private def qIndex (seg : Segment) (g row lane : Nat) : Nat :=
  let flat := g % 8 * stride seg + row * 256 + lane
  flat / stride seg % 8 * stride seg + flat / 256 % width seg * 256 + flat % 256

private def kIndex (seg : Segment) (g col lane : Nat) : Nat :=
  let flat := g % 8 * stride seg + lane * width seg + col
  flat / stride seg % 8 * stride seg + flat % width seg * 256 + flat / width seg % 256

private theorem q_address (seg : Segment) (g : Fin 8) (row : Fin (width seg)) (lane : Fin 256) :
    qIndex seg g.val row.val lane.val < size seg ∧ qIndex seg g.val row.val lane.val % 256 = lane.val := by
  have hg := g.isLt
  have hr := row.isLt
  have hl := lane.isLt
  cases seg <;> simp only [qIndex, stride, size, width] at * <;> omega

private theorem k_address (seg : Segment) (g : Fin 8) (col : Fin (width seg)) (lane : Fin 256) :
    kIndex seg g.val col.val lane.val < size seg ∧ kIndex seg g.val col.val lane.val % 256 = lane.val := by
  have hg := g.isLt
  have hc := col.isLt
  have hl := lane.isLt
  cases seg
  all_goals
    simp only [kIndex, stride, size, width] at *
    constructor
    · omega
    · first
      | have quotient : (g.val % 8 * (48 * 256) + lane.val * 48 + col.val) / 48 =
            g.val * 256 + lane.val := by omega
        rw [quotient]
        omega
      | have quotient : (g.val % 8 * (16 * 256) + lane.val * 16 + col.val) / 16 =
            g.val * 256 + lane.val := by omega
        rw [quotient]
        omega
      | have quotient : (g.val % 8 * (64 * 256) + lane.val * 64 + col.val) / 64 =
            g.val * 256 + lane.val := by omega
        rw [quotient]
        omega

private theorem widened_value {s : State Word} {seg : Segment} {query : Bool} {offset channel : Nat}
    (data : Widened s seg query) (inside : offset < size seg) (lane : offset % 256 = channel) :
    if channel = 0 then ((s.mem (dest seg query) offset).read .real).f32 = headWord query
    else IsZero ((s.mem (dest seg query) offset).read .real).f32 := by
  obtain ⟨v, word, active⟩ := data offset inside
  rw [word, read_fp]
  rw [lane] at active
  exact active

private theorem score_at (rest : Algebra Word) (seg : Segment) (g : Fin 8) (s : State Word)
    (axes : Axes (width seg) (width seg) s) (q : Widened s seg Bool.true) (k : Widened s seg Bool.false)
    (i : TileIndex [width seg, width seg]) :
    (group_run rest seg (width seg) (width seg) s g.val axes).val.mem (result seg)
      (address seg g.val i) = fp scoreWord := by
  simp only [group_run]
  erw [State.scatter_readback (result seg) (address seg g.val) _ _ i
    (address_injective seg _ _ g.val (Nat.le_refl _))]
  try dsimp only
  try simp only [canonical_fp32_load]
  let queries : Values Word .real [width seg, 256] := fun j =>
    (s.mem (dest seg Bool.true) (qIndex seg g.val j.1.val j.2.1.val)).read .real
  let keys : Values Word .real [256, width seg] := fun j =>
    (s.mem (dest seg Bool.false) (kIndex seg g.val j.2.1.val j.1.val)).read .real
  have left (j : Fin 256) := widened_value q (q_address seg g i.1 j).1 (q_address seg g i.1 j).2
  have right (j : Fin 256) := widened_value k (k_address seg g i.2.1 j).1 (k_address seg g i.2.1 j).2
  have firstQ : (queries (i.1, (0 : Fin 256), PUnit.unit)).f32 = headWord Bool.true := left 0
  have firstK : (keys ((0 : Fin 256), i.2.1, PUnit.unit)).f32 = headWord Bool.false := right 0
  have otherQ (j : Fin 256) (nonzero : j.val ≠ 0) :
      IsZero (queries (i.1, j, PUnit.unit)).f32 := by
    simpa only [if_neg nonzero] using left j
  have otherK (j : Fin 256) (nonzero : j.val ≠ 0) :
      IsZero (keys (j, i.2.1, PUnit.unit)).f32 := by
    simpa only [if_neg nonzero] using right j
  exact congrArg (Cell.mk .real)
    (local_mla_fa4_absorb_varlen_dx.WideScoreWords.score (primitive rest) (by decide : 0 < 256) queries keys i firstQ firstK otherQ otherK)

private structure Progress (seg : Segment) (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes (width seg) (width seg) t
  words : ∀ i, i < g * area seg → t.mem (result seg) i = fp scoreWord
  frame : ∀ r i, r ≠ result seg → t.mem r i = s.mem r i

private theorem keep_input {seg : Segment} {s t : State Word} {g : Nat}
    (p : Progress seg s g t) {query : Bool} (input : Widened s seg query) : Widened t seg query := by
  intro i inside
  obtain ⟨v, observed, sign⟩ := input i inside
  have distinct : dest seg query ≠ result seg := by cases seg <;> cases query <;> decide +kernel
  exact ⟨v, (p.frame _ i distinct).trans observed, sign⟩

attribute [local irreducible] prepare group_run in
private theorem advance (rest : Algebra Word) (seg : Segment) (g : Nat) (s t : State Word)
    (live : g < 8) (input : Progress seg s g t) (q : Widened s seg Bool.true) (k : Widened s seg Bool.false) :
    ∃ u, Trace (backend rest) limits (groupCode seg (width seg) (width seg))
      (t.setReg "r68_group" .nat [] (fun _ => g)) u ∧ Progress seg s (g + 1) u := by
  let w := width seg
  let a := group_run rest seg w w t g input.axes
  have trace : Trace (backend rest) limits (groupCode seg w w)
      (t.setReg "r68_group" .nat [] (fun _ => g)) a.val :=
    ⟨a.property, group_safe rest seg w w t g input.axes limits (Nat.le_refl _) (Nat.le_refl _) live
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)⟩
  refine ⟨a.val, trace, keep_axes rest seg w w t g input.axes, ?_, ?_⟩
  · intro i inside
    by_cases old : i < g * area seg
    · have outside (j : TileIndex [w, w]) : i ≠ address seg g j := by
        unfold address
        omega
      exact (frame rest seg t g input.axes _ i (.inr outside)).trans (input.words i old)
    · have lower : g * area seg ≤ i := Nat.le_of_not_gt old
      have tail : i - g * area seg < area seg := by
        rw [Nat.add_mul, Nat.one_mul] at inside
        omega
      have positive : 0 < w := by cases seg <;> decide
      let cell : TileIndex [w, w] :=
        (⟨(i - g * area seg) / (w), (Nat.div_lt_iff_lt_mul positive).2 tail⟩,
         ⟨(i - g * area seg) % (w), Nat.mod_lt _ positive⟩, PUnit.unit)
      have loc : address seg g cell = i := by
        change g * area seg + (i - g * area seg) / (w) * (w) +
          (i - g * area seg) % (w) = i
        have decompose := Nat.mod_add_div (i - g * area seg) (w)
        rw [Nat.mul_comm (w) _] at decompose
        omega
      rw [← loc]
      exact score_at rest seg ⟨g, live⟩ t input.axes (keep_input input q) (keep_input input k) cell
  · intro r i outside
    exact (frame rest seg t g input.axes r i (.inl outside)).trans (input.frame r i outside)

attribute [local irreducible] group_run relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (q : Widened s seg Bool.true) (k : Widened s seg Bool.false) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧
      MemoryAs t (result seg) (8 * area seg) (fun _ => fp scoreWord) := by
  let map := names seg
  let seed := relabel map.symm s
  let w := width seg
  let prepared := prepare rest seg w w seed
  have first : Trace (backend rest) limits (axesCode seg w w) seed prepared.val :=
    ⟨prepared.property, prepare_safe rest seg w w seed limits⟩
  have fixed : map.symm.regions = Equiv.refl RegionName := rfl
  have memory (r : RegionName) (i : Nat) : seed.mem r i = s.mem r i := by
    have cell := relabel_mem map.symm s r i
    rw [fixed] at cell
    exact cell
  have atSeed (q : Bool) (input : Widened s seg q) : Widened seed seg q := by
    intro i live
    obtain ⟨v, word, lane⟩ := input i live
    exact ⟨v, (memory _ _).trans word, lane⟩
  have init : Progress seg seed 0 prepared.val := ⟨axes_ready rest seg w w seed,
    fun i hi => False.elim (Nat.not_lt_zero i (by simpa using hi)),
    fun _ _ _ => rfl⟩
  obtain ⟨t, loop, out⟩ := indexed_loop (backend rest) limits "r68_group" 8 (groupCode seg w w)
    (Progress seg seed) prepared.val init
    (fun g u live p => advance rest seg g seed u live p (atSeed Bool.true q) (atSeed Bool.false k))
  have ran : Trace (backend rest) limits (code seg w w).surfaceBody seed t := by
    rw [partition]
    exact first.concat loop
  have caps : sourceBounds map limits = limits := rfl
  refine ⟨relabel map t, (source seg).transfer_trace (backend rest) limits s t ran.ran (caps.symm ▸ ran.safe), ?_⟩
  intro i live
  exact (relabel_mem map t (result seg) i).trans (out.words i live)

#axiomsClean q_address
#axiomsClean k_address
#axiomsClean score_at
#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateWideScoreRun
