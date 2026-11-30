import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At933

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At933

private def port_candidate_vto_copy_54  : RegionName := "candidate_vto_copy_54"
private def port_candidate_vto_copy_55  : RegionName := "candidate_vto_copy_55"
private def port_candidate_vmm_15  : RegionName := "candidate_vmm_15"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_54 := port_candidate_vto_copy_54
  let port_candidate_vto_copy_55 := port_candidate_vto_copy_55
  let port_candidate_vmm_15 := port_candidate_vmm_15
  triton {
    r178_row = tl.arange($(rows))
    r178_col = tl.arange($(cols))
    r178_lane = tl.arange($(512))
    r178_left = tl.load($(port_candidate_vto_copy_54) + ((((((r178_row[:, None] * $(512)) + r178_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r178_row[:, None] * $(512)) + r178_lane[None, :]) / $(512)) % $(32)) * $(512)) + (((r178_row[:, None] * $(512)) + r178_lane[None, :]) % $(512))), dtype=tl.float32)
    r178_right = tl.load($(port_candidate_vto_copy_55) + (((((r178_lane[:, None] * $(32)) + r178_col[None, :]) % $(32)) * $(512)) + ((((r178_lane[:, None] * $(32)) + r178_col[None, :]) / $(32)) % $(512))), dtype=tl.float32)
    r178_value = tl.dot(r178_left, r178_right)
    r178_value = r178_value.to(tl.float32)
    tl.store($(port_candidate_vmm_15) + ((r178_row[:, None] * $(32)) + r178_col[None, :]), r178_value)
  }

private theorem exact_source  : (code 256 32).surfaceBody = slice body 933 8 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r178_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r178_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r178_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++ workCode rows cols := by
  exact (List.take_append_drop 3 _).symm

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 32) 
    (in0 : 131072 ≤ limits (port_candidate_vto_copy_54)) (in1 : 16384 ≤ limits (port_candidate_vto_copy_55)) (out : 8192 ≤ limits (port_candidate_vmm_15)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) s := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 933 8) s t := by
  let p := prepare M 256 32 s
  have initial : Trace (model M) limits (axesCode 256 32) s p.val :=
    ⟨p.property, prepare_safe M 256 32 s⟩
  have ready := prepared M 256 32 s
  let t := work M 256 32 p.val ready
  have traced : Trace (model M) limits (workCode 256 32) p.val t.val :=
    ⟨t.property, work_safe M 256 32 p.val ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 256 32).symm) (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_cp_absorb_fwd

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLatentDot (queryWordAt latentWord)

def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val * 32 + i.2.1.val

private theorem injective_address (m n : Nat) (colsFit : n ≤ 32) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 256) (colsFit : n ≤ 32)
    (query : MemoryAs s "candidate_vto_copy_54" 131072 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_55" 16384 (fun _ => latentWord))
    (i : TileIndex [m,n]) :
    (work rest m n s axes).val.mem "candidate_vmm_15" (address i) = fp scoreWord := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_15" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 512) :
      (let a := i.1.val * 512 + l.val
       (s.mem "candidate_vto_copy_54" (a/16384%8*16384+a/512%32*512+a%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue (DotWords.absorbed (decide (l.val = 0)))) := by
    let a := i.1.val * 512 + l.val
    have row := i.1.isLt
    have lane := l.isLt
    have bounded : a/16384%8*16384+a/512%32*512+a%512 < 131072 := by omega
    change (s.mem "candidate_vto_copy_54" (a/16384%8*16384+a/512%32*512+a%512)).read .real = _
    rw [query _ bounded]
    unfold queryWordAt
    rw [read_fp]
    rw [show (a/16384%8*16384+a/512%32*512+a%512)%512 = l.val by dsimp [a]; omega]
  have rhs (l : Fin 512) :
      (let a := l.val * 32 + i.2.1.val
       (s.mem "candidate_vto_copy_55" (a%32*512+a/32%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) := by
    let a := l.val * 32 + i.2.1.val
    have bounded : a%32*512+a/32%512 < 16384 := by omega
    change (s.mem "candidate_vto_copy_55" (a%32*512+a/32%512)).read .real = _
    rw [latent _ bounded]
    rfl
  apply congrArg (Cell.mk .real)
  apply DotWords.candidate_score rest (show 0 < 512 by decide)
  · simpa [DotWords.absorbed] using lhs (0 : Fin 512)
  · intro l
    let a := l.val * 32 + i.2.1.val
    change (s.mem "candidate_vto_copy_55" (i.2.1.val % 32 * 512 + a / 32 % 512)).read .real = _
    have column : a % 32 = i.2.1.val % 32 := by
      unfold a
      omega
    rw [← column]
    exact rhs l
  · intro l later
    have read := lhs l
    rw [decide_eq_false later] at read
    change _ = store32 (FP.cast .fp32 .ieeeValue plus16) at read
    have widens_zero : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
    let a := i.1.val * 512 + l.val
    change (s.mem "candidate_vto_copy_54"
      (a / 16384 % 8 * 16384 + a / 512 % 32 * 512 + l.val % 512)).read .real = _
    have lane : a % 512 = l.val % 512 := by
      unfold a
      omega
    rw [← lane]
    exact read.trans (congrArg store32 widens_zero)

attribute [local irreducible] prepare work in
theorem execute_scored (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vto_copy_54" 131072 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_55" 16384 (fun _ => latentWord)) :
    ∃ t, Trace (model rest) limits (slice body 933 8) s t ∧
      MemoryAs t "candidate_vmm_15" 8192 (fun _ => fp scoreWord) := by
  let a := prepare rest 256 32 s
  let axes := prepared rest 256 32 s
  let t := work rest 256 32 a.val axes
  have initial : Trace (model rest) limits (axesCode 256 32) s a.val :=
    ⟨a.property, prepare_safe rest 256 32 s⟩
  have final : Trace (model rest) limits (workCode 256 32) a.val t.val :=
    ⟨t.property, work_safe rest 256 32 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have q : MemoryAs a.val "candidate_vto_copy_54" 131072 queryWordAt := by
    intro i inside
    rw [same]
    exact query i inside
  have k : MemoryAs a.val "candidate_vto_copy_55" 16384 (fun _ => latentWord) := by
    intro i inside
    rw [same]
    exact latent i inside
  refine ⟨t.val, pin (pin (initial.concat final) (partition 256 32).symm) (exact_source), ?_⟩
  exact flattenWords (rows := 256) "candidate_vmm_15" t.val (by decide : 0 < 32) (fun _ => fp scoreWord)
    (fun i => words rest 256 32 a.val axes (by decide) (by decide) q k i)

#axiomsClean execute_scored

end At933

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At933
