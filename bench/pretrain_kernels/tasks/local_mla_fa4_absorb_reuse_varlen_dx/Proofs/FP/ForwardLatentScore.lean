import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardPacks
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardLatentScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp arithmetic scoreWord
  supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open ForwardPacks (Packed)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def target : Segment → RegionName
  | .first => "candidate_vmm_3"
  | .middle => "candidate_vmm_5"
  | .last => "candidate_vmm_7"

private def sourceOffset : Segment → Nat
  | .first => 348
  | .middle => 442
  | .last => 536

private def stem : Segment → String
  | .first => "r68"
  | .middle => "r84"
  | .last => "r100"

private def entries (seg : Segment) : List (RegName × RegName) :=
  match seg with
  | .first => []
  | .middle | .last => ["_row", "_col", "_lane", "_left", "_right", "_value"].flatMap fun s =>
    [("r68" ++ s, stem seg ++ s), (stem seg ++ s, "r68" ++ s)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (entries seg)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def size (seg : Segment) := 8 * width seg * width seg

private def code (seg : Segment) (rows cols : Nat) : ComputeKernel :=
  let span := width seg
  let qBlock := span * 512
  let q := ForwardPacks.target seg .latentQuery
  let k := ForwardPacks.target seg .latentKey
  let out := target seg
  triton {
    r68_row = tl.arange($(rows))
    r68_col = tl.arange($(cols))
    r68_lane = tl.arange($(512))
    r68_left = tl.load($(q) + ((((((r68_row[:, None] * $(512)) + r68_lane[None, :]) / $(qBlock)) % $(8)) * $(qBlock)) + (((((r68_row[:, None] * $(512)) + r68_lane[None, :]) / $(512)) % $(span)) * $(512)) + (((r68_row[:, None] * $(512)) + r68_lane[None, :]) % $(512))), dtype=tl.float32)
    r68_right = tl.load($(k) + (((((r68_lane[:, None] * $(span)) + r68_col[None, :]) % $(span)) * $(512)) + ((((r68_lane[:, None] * $(span)) + r68_col[None, :]) / $(span)) % $(512))), dtype=tl.float32)
    r68_value = tl.dot(r68_left, r68_right)
    r68_value = r68_value.to(tl.float32)
    tl.store($(out) + ((r68_row[:, None] * $(span)) + r68_col[None, :]), r68_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (sourceOffset seg)).take 8

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * width seg) (width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def axesCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.take 3
private def bodyCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.drop 3

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r68_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r68_col" = some (fun i => i.1.val)
  lane : s.regs .nat [512] "r68_lane" = some (fun i => i.1.val)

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

private def work (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) :
    {t : State Word // run (backend rest) (bodyCode seg rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [bodyCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    axes.row, axes.col, axes.lane]
  try rfl

private theorem safeWork (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (b : RegionName → Nat) (rowsFit : rows ≤ 8 * width seg)
    (colsFit : cols ≤ width seg)
    (qFit : ForwardPacks.size seg .latentQuery ≤ b (ForwardPacks.target seg .latentQuery))
    (kFit : ForwardPacks.size seg .latentKey ≤ b (ForwardPacks.target seg .latentKey))
    (out : size seg ≤ b (target seg)) :
    Safety.traceSafeList (backend rest) b (bodyCode seg rows cols) s := by
  simp [bodyCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    axes.row, axes.col, axes.lane, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive]
  repeat' constructor
  all_goals
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      cases seg <;> simp only [size, width] at * <;> omega
    | refine Nat.lt_of_lt_of_le ?_ qFit
      cases seg <;> simp only [ForwardPacks.size, ForwardPacks.lanes, ForwardPacks.heads, width] at * <;> omega
    | refine Nat.lt_of_lt_of_le ?_ kFit
      cases seg <;> simp only [ForwardPacks.size, ForwardPacks.lanes, ForwardPacks.heads, width] at * <;> omega

private def index {m n : Nat} (seg : Segment) (i : TileIndex [m, n]) :=
  i.1.val * width seg + i.2.1.val

private theorem injective_index (seg : Segment) (m n : Nat) (fit : n ≤ width seg) :
    Function.Injective (@index m n seg) := by
  intro x y eq
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold index at eq
  cases seg <;> simp only [width] at *
  all_goals
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def qAddress (seg : Segment) (r k : Nat) :=
  let span := width seg
  let i := r * 512 + k
  i / (span * 512) % 8 * (span * 512) + i / 512 % span * 512 + k % 512

private def kAddress (seg : Segment) (k c : Nat) :=
  let span := width seg
  let i := k * span + c
  c % span * 512 + i / span % 512

private def queries (s : State Word) (seg : Segment) (rows : Nat) : Values Word .real [rows, 512] :=
  fun i => (s.mem (ForwardPacks.target seg .latentQuery) (qAddress seg i.1.val i.2.1.val)).read .real

private def keys (s : State Word) (seg : Segment) (cols : Nat) : Values Word .real [512, cols] :=
  fun i => (s.mem (ForwardPacks.target seg .latentKey) (kAddress seg i.1.val i.2.1.val)).read .real

private theorem value_at (rest : Algebra Word) (seg : Segment) (s : State Word) (m n : Nat)
    (axes : Axes m n s) (colsFit : n ≤ width seg) (i : TileIndex [m, n])
    (q : Packed seg .latentQuery s) (k : Packed seg .latentKey s) :
    (work rest seg m n s axes).val.mem (target seg) (index seg i) = fp scoreWord := by
  have reduction : values (scalar (arithmetic (primitive rest))) .fp32 .fp32 []
      (queries s seg m) (keys s seg n) i = store32 scoreWord := by
    apply ForwardScoreWords.latent_score (primitive rest) (by decide)
    · intro lane
      let a := qAddress seg i.1.val lane.val
      have live : a < ForwardPacks.size seg .latentQuery := by
        have hl := lane.isLt
        cases seg <;> dsimp [a, qAddress, width, ForwardPacks.size, ForwardPacks.heads, ForwardPacks.lanes] <;> omega
      have low : a % 512 = lane.val := by
        have hl := lane.isLt
        cases seg <;> dsimp [a, qAddress, width] <;> omega
      obtain ⟨word, cell, bit⟩ := q a live
      change ((s.mem (ForwardPacks.target seg .latentQuery) a).read .real).f32 = _
      rw [cell, read_fp]
      change word = _
      change word = ForwardScoreWords.queryWord (decide (a % 512 = 0)) at bit
      rw [low] at bit
      exact bit
    · intro lane
      let a := kAddress seg lane.val i.2.1.val
      have live : a < ForwardPacks.size seg .latentKey := by
        cases seg <;> dsimp [a, kAddress, width, ForwardPacks.size, ForwardPacks.heads, ForwardPacks.lanes] <;> omega
      obtain ⟨word, cell, bit⟩ := k a live
      change ((s.mem (ForwardPacks.target seg .latentKey) a).read .real).f32 = _
      rw [cell, read_fp]
      exact bit
  simp only [work]
  erw [State.scatter_readback (target seg) (index seg) _ _ i (injective_index seg m n colsFit)]
  change Cell.mk .real ((backend rest).cast (some .fp32) .real .real
    (values (scalar (arithmetic (primitive rest))) .fp32 .fp32 []
      (queries s seg m) (keys s seg n) i)) = fp scoreWord
  rw [reduction]
  rfl

abbrev Scores (seg : Segment) (s : State Word) := MemoryAs s (target seg) (size seg) (fun _ => fp scoreWord)

private abbrev limits := BufferBounds.bounds

attribute [local irreducible] work relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (q : Packed seg .latentQuery s) (k : Packed seg .latentKey s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Scores seg t := by
  let ren := names seg
  let u := relabel ren.symm s
  let m := 8 * width seg
  let n := width seg
  let a := prepare rest seg m n u
  have axes : Axes m n a.val := by
    unfold a prepare
    constructor <;> simp [State.setReg, axesCode, code]
  have sameMemory : a.val.mem = u.mem := rfl
  have qa : Packed seg .latentQuery a.val := by
    intro i live
    rw [sameMemory]
    obtain ⟨v, cell, word⟩ := q i live
    exact ⟨v, (relabel_mem ren.symm s (ForwardPacks.target seg .latentQuery) i).trans cell, word⟩
  have ka : Packed seg .latentKey a.val := by
    intro i live
    rw [sameMemory]
    obtain ⟨v, cell, word⟩ := k i live
    exact ⟨v, (relabel_mem ren.symm s (ForwardPacks.target seg .latentKey) i).trans cell, word⟩
  let b := work rest seg m n a.val axes
  have caps : sourceBounds ren limits = limits := rfl
  have head : Trace (backend rest) limits (axesCode seg m n) u a.val :=
    ⟨a.property, safePrepare rest seg m n u limits⟩
  have tail : Trace (backend rest) limits (bodyCode seg m n) a.val b.val :=
    ⟨b.property, safeWork rest seg m n a.val axes limits (Nat.le_refl _) (Nat.le_refl _)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)⟩
  have complete : Trace (backend rest) limits (code seg m n).surfaceBody u b.val := by
    simpa only [axesCode, bodyCode, List.take_append_drop] using head.concat tail
  refine ⟨relabel ren b.val, (source seg).transfer_trace (backend rest) limits s b.val
    complete.ran (caps.symm ▸ complete.safe), ?_⟩
  intro off seen
  have hw : 0 < width seg := by cases seg <;> decide
  let i : TileIndex [m, n] :=
    (⟨off / width seg, (Nat.div_lt_iff_lt_mul hw).2 seen⟩, ⟨off % width seg, Nat.mod_lt _ hw⟩, PUnit.unit)
  have address : index seg i = off := by
    change off / width seg * width seg + off % width seg = off
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  exact (relabel_mem ren b.val (target seg) off).trans
    (address ▸ value_at rest seg a.val m n axes (Nat.le_refl _) i qa ka)

#axiomsClean source
#axiomsClean safeWork
#axiomsClean value_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardLatentScore
