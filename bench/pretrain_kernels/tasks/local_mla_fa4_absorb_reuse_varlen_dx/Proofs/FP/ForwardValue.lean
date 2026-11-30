import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardPacks
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardValueWords
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValue

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf arithmetic supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width start)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_varlen_dx.ScoreNormalization

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def target : Segment → RegionName
  | .first => "candidate_vmm_4"
  | .middle => "candidate_vmm_6"
  | .last => "candidate_vmm_8"

private def sourceOffset : Segment → Nat
  | .first => 399
  | .middle => 493
  | .last => 587

private def stem : Segment → String
  | .first => "r77"
  | .middle => "r93"
  | .last => "r109"

private def entries (seg : Segment) : List (RegName × RegName) :=
  match seg with
  | .first => []
  | .middle | .last => ["_row", "_col", "_lane", "_left", "_right", "_value"].flatMap fun s =>
    [("r77" ++ s, stem seg ++ s), (stem seg ++ s, "r77" ++ s)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (entries seg)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def size (seg : Segment) := 8 * width seg * 512

def weightsRegion : Segment → RegionName
  | .first => "candidate_vto_copy_26"
  | .middle => "candidate_vto_copy_31"
  | .last => "candidate_vto_copy_36"

private def weightSize (seg : Segment) := 8 * width seg * width seg

abbrev Weights (seg : Segment) (s : State Word) :=
  MemoryAs s (weightsRegion seg) (weightSize seg) (fun i => bf (Narrow.narrowedWord seg i))

abbrev Latent (s : State Word) :=
  MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf keyLatent)

private def code (seg : Segment) (rows cols : Nat) : ComputeKernel :=
  let span := width seg
  let block := span * span
  let q := weightsRegion seg
  let k : RegionName := "candidate_vto_copy_21"
  let out := target seg
  if start seg = 0 then triton {
    r77_row = tl.arange($(rows))
    r77_col = tl.arange($(cols))
    r77_lane = tl.arange($(span))
    r77_left = tl.load($(q) + ((((((r77_row[:, None] * $(span)) + r77_lane[None, :]) / $(block)) % $(8)) * $(block)) + (((((r77_row[:, None] * $(span)) + r77_lane[None, :]) / $(span)) % $(span)) * $(span)) + (((r77_row[:, None] * $(span)) + r77_lane[None, :]) % $(span))), dtype=tl.bfloat16)
    r77_right = tl.load($(k) + ((((((r77_lane[:, None] * $(512)) + r77_col[None, :]) / $(512)) % $(span)) * $(512)) + (((r77_lane[:, None] * $(512)) + r77_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r77_value = tl.dot(r77_left, r77_right)
    r77_value = r77_value.to(tl.bfloat16)
    tl.store($(out) + ((r77_row[:, None] * $(512)) + r77_col[None, :]), r77_value)
  }
  else triton {
    r77_row = tl.arange($(rows))
    r77_col = tl.arange($(cols))
    r77_lane = tl.arange($(span))
    r77_left = tl.load($(q) + ((((((r77_row[:, None] * $(span)) + r77_lane[None, :]) / $(block)) % $(8)) * $(block)) + (((((r77_row[:, None] * $(span)) + r77_lane[None, :]) / $(span)) % $(span)) * $(span)) + (((r77_row[:, None] * $(span)) + r77_lane[None, :]) % $(span))), dtype=tl.bfloat16)
    r77_right = tl.load($(k) + ((((((r77_lane[:, None] * $(512)) + r77_col[None, :]) / $(512)) % $(span)) * $(512)) + (((r77_lane[:, None] * $(512)) + r77_col[None, :]) % $(512)) + $(start seg * 512)), dtype=tl.bfloat16)
    r77_value = tl.dot(r77_left, r77_right)
    r77_value = r77_value.to(tl.bfloat16)
    tl.store($(out) + ((r77_row[:, None] * $(512)) + r77_col[None, :]), r77_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (sourceOffset seg)).take 8

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * width seg) 512).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def axesCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.take 3
private def bodyCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.drop 3

private structure Axes (seg : Segment) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r77_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r77_col" = some (fun i => i.1.val)
  lane : s.regs .nat [width seg] "r77_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode seg rows cols) s = some t} := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [axesCode, code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, Option.bind]
    try rfl

private theorem safePrepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat)
    (s : State Word) (b : RegionName → Nat) :
    Safety.traceSafeList (backend rest) b (axesCode seg rows cols) s := by
  cases seg <;> simp [axesCode, code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, natLe, natLt, Option.bind, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word)
    (axes : Axes seg rows cols s) :
    {t : State Word // run (backend rest) (bodyCode seg rows cols) s = some t} := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [bodyCode, code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    axes.row, axes.col, axes.lane]
    try rfl

private theorem safeWork (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word)
    (axes : Axes seg rows cols s) (b : RegionName → Nat) (rowsFit : rows ≤ 8 * width seg)
    (colsFit : cols ≤ 512) (qFit : weightSize seg ≤ b (weightsRegion seg))
    (kFit : 65536 ≤ b "candidate_vto_copy_21")
    (out : size seg ≤ b (target seg)) :
    Safety.traceSafeList (backend rest) b (bodyCode seg rows cols) s := by
  cases seg
  all_goals
    simp [bodyCode, code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat,
    toFloat, backend, supported16, supported32, supportedUntyped, canonical_fp32_load,
    axes.row, axes.col, axes.lane, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      simp only [size, width] at *
      omega
    | refine Nat.lt_of_lt_of_le ?_ qFit
      simp only [weightSize, width] at *
      omega
    | refine Nat.lt_of_lt_of_le ?_ kFit
      simp only [start, width] at *
      omega

private def index {m n : Nat} (i : TileIndex [m, n]) :=
  i.1.val * 512 + i.2.1.val

private theorem injective_index (m n : Nat) (fit : n ≤ 512) : Function.Injective (@index m n) := by
  intro x y eq
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold index at eq
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def qAddress (seg : Segment) (r k : Nat) :=
  let span := width seg
  let i := r * span + k
  i / (span * span) % 8 * (span * span) + i / span % span * span + k % span

private def vAddress (seg : Segment) (k c : Nat) :=
  let i := k * 512 + c
  i / 512 % width seg * 512 + c % 512 + start seg * 512

def localRow (seg : Segment) (off : Nat) : Fin (width seg) :=
  ⟨off / 512 % width seg, Nat.mod_lt _ (by cases seg <;> decide)⟩

abbrev Results (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (size seg) (fun off => bf (ForwardValueWords.word (localRow seg off)))

private def probabilities (s : State Word) (seg : Segment) (rows : Nat) : Values Word .bf16 [rows, width seg] :=
  fun i => (s.mem (weightsRegion seg) (qAddress seg i.1.val i.2.1.val)).read .bf16

private def latentValues (s : State Word) (seg : Segment) (cols : Nat) : Values Word .bf16 [width seg, cols] :=
  fun i => (s.mem "candidate_vto_copy_21" (vAddress seg i.1.val i.2.1.val)).read .bf16

private theorem value_at (rest : Algebra Word) (seg : Segment) (s : State Word) (m n : Nat)
    (a : Axes seg m n s) (colsFit : n ≤ 512) (i : TileIndex [m, n])
    (q : Weights seg s) (v : Latent s) :
    (work rest seg m n s a).val.mem (target seg) (index i) =
      bf (ForwardValueWords.word (localRow seg (index i))) := by
  have exact_value := ForwardValueWords.value rest (probabilities s seg m) (latentValues s seg n) i
    (localRow seg (index i))
  have qWords (lane : Fin (width seg)) :
      (probabilities s seg m (i.1, lane, PUnit.unit)).bf =
        ForwardValueWords.weight16 (localRow seg (index i)) lane := by
    let off := qAddress seg i.1.val lane.val
    have laneFit := lane.isLt
    have colFit := i.2.1.isLt
    have bound : off < weightSize seg := by cases seg <;> dsimp [off, qAddress, width, weightSize] at * <;> omega
    have row : Softmax.row seg off = localRow seg (index i) := by
      apply Fin.ext
      cases seg <;> dsimp [Softmax.row, localRow, index, off, qAddress, width] at * <;> omega
    have reduction : Softmax.lane seg off = lane := by
      apply Fin.ext
      cases seg <;> dsimp [Softmax.lane, off, qAddress, width] at * <;> omega
    change ((s.mem (weightsRegion seg) off).read .bf16).bf = _
    rw [q off bound, read_bf]
    change FP.cast .bf16 .ieeeValue
      (local_mla_fa4_absorb_varlen_dx.SegmentRowWords.probability (Softmax.row seg off) (Softmax.lane seg off)) = _
    rw [row, reduction]
    rfl
  have vWords (lane : Fin (width seg)) :
      (latentValues s seg n (lane, i.2.1, PUnit.unit)).bf = keyLatent := by
    let off := vAddress seg lane.val i.2.1.val
    have bound : off < 65536 := by cases seg <;> dsimp [off, vAddress, width, start] <;> omega
    change ((s.mem "candidate_vto_copy_21" off).read .bf16).bf = _
    rw [v off bound, read_bf]
    rfl
  cases seg
  all_goals
    simp only [work]
    erw [State.scatter_readback _ index _ _ i (injective_index m n colsFit)]
    exact exact_value qWords vWords

private abbrev limits := BufferBounds.bounds

attribute [local irreducible] work relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (q : Weights seg s) (v : Latent s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Results seg t := by
  let ren := names seg
  let u := relabel ren.symm s
  let m := 8 * width seg
  let a := prepare rest seg m 512 u
  have axes : Axes seg m 512 a.val := by
    cases seg <;> unfold a prepare <;> constructor <;> simp [State.setReg, axesCode, code]
  have sameMemory : a.val.mem = u.mem := by cases seg <;> rfl
  have qa : Weights seg a.val := by
    intro i live
    rw [sameMemory]
    exact (relabel_mem ren.symm s (weightsRegion seg) i).trans (q i live)
  have va : Latent a.val := by
    intro i live
    rw [sameMemory]
    exact (relabel_mem ren.symm s "candidate_vto_copy_21" i).trans (v i live)
  let b := work rest seg m 512 a.val axes
  have caps : sourceBounds ren limits = limits := rfl
  have head : Trace (backend rest) limits (axesCode seg m 512) u a.val :=
    ⟨a.property, safePrepare rest seg m 512 u limits⟩
  have tail : Trace (backend rest) limits (bodyCode seg m 512) a.val b.val :=
    ⟨b.property, safeWork rest seg m 512 a.val axes limits (Nat.le_refl _) (Nat.le_refl _)
      (by cases seg <;> decide +kernel) (by decide +kernel) (by cases seg <;> decide +kernel)⟩
  have complete : Trace (backend rest) limits (code seg m 512).surfaceBody u b.val := by
    simpa only [axesCode, bodyCode, List.take_append_drop] using head.concat tail
  refine ⟨relabel ren b.val, (source seg).transfer_trace (backend rest) limits s b.val
    complete.ran (caps.symm ▸ complete.safe), ?_⟩
  intro off seen
  let i : TileIndex [m, 512] :=
    (⟨off / 512, (Nat.div_lt_iff_lt_mul (by decide : 0 < 512)).2 seen⟩,
     ⟨off % 512, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have address : index i = off := by
    change off / 512 * 512 + off % 512 = off
    omega
  exact (relabel_mem ren b.val (target seg) off).trans
    (address ▸ value_at rest seg a.val m 512 axes (Nat.le_refl _) i qa va)

#axiomsClean source
#axiomsClean safeWork
#axiomsClean value_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValue
