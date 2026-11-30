import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardPacks
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardRotaryScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp arithmetic indexed_loop
  supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open ForwardPacks (Packed)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def target : Segment → RegionName
  | .first => "candidate_vbmm_1"
  | .middle => "candidate_vbmm_2"
  | .last => "candidate_vbmm_3"

private def sourceOffset : Segment → Nat
  | .first => 334
  | .middle => 428
  | .last => 522

private def stem : Segment → String
  | .first => "r65"
  | .middle => "r81"
  | .last => "r97"

private def entries (seg : Segment) : List (RegName × RegName) :=
  match seg with
  | .first => []
  | .middle | .last =>
    ["_row", "_col", "_lane", "_left", "_right", "_value", "_group"].flatMap fun s =>
      [("r65" ++ s, stem seg ++ s), (stem seg ++ s, "r65" ++ s)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (entries seg)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def area (seg : Segment) := width seg * width seg

def size (seg : Segment) := 8 * area seg

private def code (seg : Segment) (rows cols : Nat) : ComputeKernel :=
  let span := width seg
  let pitch := span * 64
  let block := area seg
  let q := ForwardPacks.target seg .rotaryQuery
  let k := ForwardPacks.target seg .rotaryKey
  let out := target seg
  triton {
    r65_row = tl.arange($(rows))
    r65_col = tl.arange($(cols))
    r65_lane = tl.arange($(64))
    for r65_group in range($(8)) {
      r65_left = tl.load($(q) + (((((((r65_group % $(8)) * $(pitch)) + (r65_row[:, None] * $(64)) + r65_lane[None, :]) / $(pitch)) % $(8)) * $(pitch)) + ((((((r65_group % $(8)) * $(pitch)) + (r65_row[:, None] * $(64)) + r65_lane[None, :]) / $(64)) % $(span)) * $(64)) + ((((r65_group % $(8)) * $(pitch)) + (r65_row[:, None] * $(64)) + r65_lane[None, :]) % $(64))), dtype=tl.float32)
      r65_right = tl.load($(k) + ((((((r65_group % $(8)) * $(pitch)) + (r65_lane[:, None] * $(span)) + r65_col[None, :]) % $(span)) * $(64)) + (((((r65_group % $(8)) * $(pitch)) + (r65_lane[:, None] * $(span)) + r65_col[None, :]) / $(span)) % $(64))), dtype=tl.float32)
      r65_value = tl.dot(r65_left, r65_right)
      r65_value = r65_value.to(tl.float32)
      tl.store($(out) + ((r65_group * $(block)) + (r65_row[:, None] * $(span)) + r65_col[None, :]), r65_value)
    }
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (sourceOffset seg)).take 4

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (width seg) (width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def axesCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.take 3

private def groupCode (seg : Segment) (rows cols : Nat) : List ComputeStmt :=
  match ((code seg rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (seg : Segment) (rows cols : Nat) :
    (code seg rows cols).surfaceBody = axesCode seg rows cols ++
      [.forRangeDyn "r65_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode seg rows cols)] := rfl

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r65_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r65_col" = some (fun i => i.1.val)
  lane : s.regs .nat [64] "r65_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode seg rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, Option.bind]
  try rfl

private theorem safePrepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat)
    (s : State Word) (b : RegionName → Nat) :
    Safety.traceSafeList (backend rest) b (axesCode seg rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, Option.bind, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (g : Nat)
    (a : Axes rows cols s) :
    {t : State Word // run (backend rest) (groupCode seg rows cols)
      (s.setReg "r65_group" .nat [] (fun _ => g)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    a.row, a.col, a.lane]
  try rfl

private theorem safeWork (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (g : Nat)
    (a : Axes rows cols s) (b : RegionName → Nat) (rowsFit : rows ≤ width seg)
    (colsFit : cols ≤ width seg) (gFit : g < 8)
    (qFit : ForwardPacks.size seg .rotaryQuery ≤ b (ForwardPacks.target seg .rotaryQuery))
    (kFit : ForwardPacks.size seg .rotaryKey ≤ b (ForwardPacks.target seg .rotaryKey))
    (out : size seg ≤ b (target seg)) :
    Safety.traceSafeList (backend rest) b (groupCode seg rows cols)
      (s.setReg "r65_group" .nat [] (fun _ => g)) := by
  simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    a.row, a.col, a.lane, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive]
  repeat' constructor
  all_goals
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      cases seg <;> simp only [size, area, width] at * <;> omega
    | refine Nat.lt_of_lt_of_le ?_ qFit
      cases seg <;> simp only [ForwardPacks.size, ForwardPacks.lanes, ForwardPacks.heads, width] at * <;> omega
    | refine Nat.lt_of_lt_of_le ?_ kFit
      cases seg <;> simp only [ForwardPacks.size, ForwardPacks.lanes, ForwardPacks.heads, width] at * <;> omega

private theorem keepAxes (rest : Algebra Word) (seg : Segment) (rows cols : Nat)
    (s : State Word) (g : Nat) (a : Axes rows cols s) : Axes rows cols (work rest seg rows cols s g a).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, a.row, a.col, a.lane]

private def index {m n : Nat} (seg : Segment) (g : Nat) (i : TileIndex [m, n]) :=
  g * area seg + i.1.val * width seg + i.2.1.val

private theorem injective_index (seg : Segment) (m n g : Nat) (fit : n ≤ width seg) :
    Function.Injective (@index m n seg g) := by
  intro x y eq
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold index at eq
  cases seg <;> simp only [width] at *
  all_goals
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem frame (rest : Algebra Word) (seg : Segment) (g : Nat) (s : State Word)
    (a : Axes (width seg) (width seg) s) (r : RegionName) (i : Nat)
    (outside : r ≠ target seg ∨ ∀ j : TileIndex [width seg, width seg], i ≠ index seg g j) :
    (work rest seg _ _ s g a).val.mem r i = s.mem r i := by
  simp only [work]
  exact State.scatter_frame (target seg) (index seg g) _ _ r i
    (outside.imp_right fun h j _ => h j) _

private def qAddress (seg : Segment) (g r k : Nat) :=
  let span := width seg
  let pitch := span * 64
  let i := g % 8 * pitch + r * 64 + k
  i / pitch % 8 * pitch + i / 64 % span * 64 + i % 64

private def kAddress (seg : Segment) (g k c : Nat) :=
  let span := width seg
  let i := g % 8 * (span * 64) + k * span + c
  i % span * 64 + i / span % 64

private def queries (s : State Word) (seg : Segment) (g rows : Nat) : Values Word .real [rows, 64] :=
  fun i => (s.mem (ForwardPacks.target seg .rotaryQuery) (qAddress seg g i.1.val i.2.1.val)).read .real

private def keys (s : State Word) (seg : Segment) (g cols : Nat) : Values Word .real [64, cols] :=
  fun i => (s.mem (ForwardPacks.target seg .rotaryKey) (kAddress seg g i.1.val i.2.1.val)).read .real

private theorem zero_at (rest : Algebra Word) (seg : Segment) (g : Nat) (s : State Word)
    (axes : Axes (width seg) (width seg) s) (i : TileIndex [width seg, width seg])
    (q : Packed seg .rotaryQuery s) (k : Packed seg .rotaryKey s) :
    (work rest seg _ _ s g axes).val.mem (target seg) (index seg g i) = fp zero32 := by
  have reduction : values (scalar (arithmetic (primitive rest))) .fp32 .fp32 []
      (queries s seg g (width seg)) (keys s seg g (width seg)) i = store32 zero32 := by
    apply ForwardScoreWords.rotary_score (primitive rest)
    · intro lane
      let a := qAddress seg g i.1.val lane.val
      have live : a < ForwardPacks.size seg .rotaryQuery := by
        cases seg <;> dsimp [a, qAddress, width, ForwardPacks.size, ForwardPacks.heads, ForwardPacks.lanes] <;> omega
      obtain ⟨word, cell, bit⟩ := q a live
      change IsZero ((s.mem (ForwardPacks.target seg .rotaryQuery) a).read .real).f32
      rw [cell, read_fp]
      exact bit
    · intro lane
      let a := kAddress seg g lane.val i.2.1.val
      have live : a < ForwardPacks.size seg .rotaryKey := by
        cases seg <;> dsimp [a, kAddress, width, ForwardPacks.size, ForwardPacks.heads, ForwardPacks.lanes] <;> omega
      obtain ⟨word, cell, bit⟩ := k a live
      change IsZero ((s.mem (ForwardPacks.target seg .rotaryKey) a).read .real).f32
      rw [cell, read_fp]
      exact bit
  simp only [work]
  erw [State.scatter_readback (target seg) (index seg g) _ _ i
    (injective_index seg _ _ g (Nat.le_refl _))]
  change Cell.mk .real ((backend rest).cast (some .fp32) .real .real
    (values (scalar (arithmetic (primitive rest))) .fp32 .fp32 []
      (queries s seg g (width seg)) (keys s seg g (width seg)) i)) = fp zero32
  rw [reduction]
  rfl

private abbrev limits := BufferBounds.bounds

abbrev Scores (seg : Segment) (s : State Word) := MemoryAs s (target seg) (size seg) (fun _ => fp zero32)

private structure Progress (seg : Segment) (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes (width seg) (width seg) t
  readback : ∀ i, i < g * area seg → t.mem (target seg) i = fp zero32
  unchanged : ∀ r i, r ≠ target seg → t.mem r i = s.mem r i

private theorem slot (seg : Segment) (g i : Nat) (lo : g * area seg ≤ i) (hi : i < (g + 1) * area seg) :
    ∃ j : TileIndex [width seg, width seg], index seg g j = i := by
  have h : 0 < width seg := by cases seg <;> decide
  have bound : i - g * area seg < area seg := by rw [Nat.add_mul, Nat.one_mul] at hi; omega
  refine ⟨(⟨(i - g * area seg) / width seg, (Nat.div_lt_iff_lt_mul h).2 bound⟩,
    ⟨(i - g * area seg) % width seg, Nat.mod_lt _ h⟩, PUnit.unit), ?_⟩
  change g * area seg + (i - g * area seg) / width seg * width seg +
    (i - g * area seg) % width seg = i
  let off := i - g * area seg
  have divMod : off / width seg * width seg + off % width seg = off := by
    calc
      _ = off % width seg + width seg * (off / width seg) := by ac_rfl
      _ = off := Nat.mod_add_div off (width seg)
  rw [Nat.add_assoc, divMod]
  exact Nat.add_sub_of_le lo

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (seg : Segment) (g : Nat) (s t : State Word) (active : g < 8)
    (p : Progress seg s g t) (q : Packed seg .rotaryQuery s) (k : Packed seg .rotaryKey s) :
    ∃ u, Trace (backend rest) limits (groupCode seg (width seg) (width seg))
      (t.setReg "r65_group" .nat [] (fun _ => g)) u ∧ Progress seg s (g + 1) u := by
  let u := work rest seg _ _ t g p.axes
  have ran : Trace (backend rest) limits (groupCode seg (width seg) (width seg))
      (t.setReg "r65_group" .nat [] (fun _ => g)) u.val :=
    ⟨u.property, safeWork rest seg _ _ t g p.axes limits (Nat.le_refl _) (Nat.le_refl _) active
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)⟩
  have q' : Packed seg .rotaryQuery t := by
    intro i live
    rw [p.unchanged _ i (by cases seg <;> decide)]
    exact q i live
  have k' : Packed seg .rotaryKey t := by
    intro i live
    rw [p.unchanged _ i (by cases seg <;> decide)]
    exact k i live
  refine ⟨u.val, ran, keepAxes rest seg _ _ t g p.axes, ?_, ?_⟩
  · intro i live
    by_cases old : i < g * area seg
    · have misses (j : TileIndex [width seg, width seg]) : i ≠ index seg g j := by unfold index; omega
      exact (frame rest seg g t p.axes _ i (.inr misses)).trans (p.readback i old)
    · obtain ⟨j, hj⟩ := slot seg g i (Nat.le_of_not_gt old) live
      rw [← hj]
      exact zero_at rest seg g t p.axes j q' k'
  · intro r i other
    exact (frame rest seg g t p.axes r i (.inl other)).trans (p.unchanged r i other)

attribute [local irreducible] work relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (q : Packed seg .rotaryQuery s) (k : Packed seg .rotaryKey s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Scores seg t := by
  let ren := names seg
  let seed := relabel ren.symm s
  let w := width seg
  let a := prepare rest seg w w seed
  have axes : Axes w w a.val := by
    unfold a prepare
    constructor <;> simp [State.setReg, axesCode, code]
  have sameMemory : a.val.mem = seed.mem := rfl
  have init : Progress seg a.val 0 a.val :=
    ⟨axes, fun i invalid => False.elim (by omega), fun _ _ _ => rfl⟩
  have q' : Packed seg .rotaryQuery a.val := by
    intro i live
    rw [sameMemory]
    obtain ⟨v, cell, word⟩ := q i live
    exact ⟨v, (relabel_mem ren.symm s (ForwardPacks.target seg .rotaryQuery) i).trans cell, word⟩
  have k' : Packed seg .rotaryKey a.val := by
    intro i live
    rw [sameMemory]
    obtain ⟨v, cell, word⟩ := k i live
    exact ⟨v, (relabel_mem ren.symm s (ForwardPacks.target seg .rotaryKey) i).trans cell, word⟩
  obtain ⟨t, loop, seen⟩ := indexed_loop (backend rest) limits "r65_group" 8 (groupCode seg w w)
    (Progress seg a.val) a.val init (fun g u active p => advance rest seg g a.val u active p q' k')
  have checked : Trace (backend rest) limits (code seg w w).surfaceBody seed t := by
    rw [partition]
    exact (⟨a.property, safePrepare rest seg w w seed limits⟩ : Trace (backend rest) limits
      (axesCode seg w w) seed a.val).concat loop
  have caps : sourceBounds ren limits = limits := rfl
  exact ⟨relabel ren t, (source seg).transfer_trace (backend rest) limits s t checked.ran (caps.symm ▸ checked.safe),
    fun i active => (relabel_mem ren t (target seg) i).trans (seen.readback i active)⟩

#axiomsClean source
#axiomsClean safeWork
#axiomsClean zero_at
#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardRotaryScore
