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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At984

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


namespace At984

private def port_candidate_vto_copy_56  : RegionName := "candidate_vto_copy_56"
private def port_candidate_vcat_7  : RegionName := "candidate_vcat_7"
private def port_candidate_vmm_16  : RegionName := "candidate_vmm_16"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_56 := port_candidate_vto_copy_56
  let port_candidate_vcat_7 := port_candidate_vcat_7
  let port_candidate_vmm_16 := port_candidate_vmm_16
  triton {
    r187_row = tl.arange($(rows))
    r187_col = tl.arange($(cols))
    r187_lane = tl.arange($(32))
    r187_left = tl.load($(port_candidate_vto_copy_56) + ((((((r187_row[:, None] * $(32)) + r187_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + (((((r187_row[:, None] * $(32)) + r187_lane[None, :]) / $(32)) % $(32)) * $(32)) + (((r187_row[:, None] * $(32)) + r187_lane[None, :]) % $(32))), dtype=tl.bfloat16)
    r187_right = tl.load($(port_candidate_vcat_7) + ((((((r187_lane[:, None] * $(512)) + r187_col[None, :]) / $(512)) % $(32)) * $(576)) + (((r187_lane[:, None] * $(512)) + r187_col[None, :]) % $(512)) + $(110592)), dtype=tl.bfloat16)
    r187_value = tl.dot(r187_left, r187_right)
    r187_value = r187_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_16) + ((r187_row[:, None] * $(512)) + r187_col[None, :]), r187_value)
  }

private theorem exact_source  : (code 256 512).surfaceBody = slice body 984 8 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r187_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r187_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [32] "r187_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 512) 
    (in0 : 8192 ≤ limits (port_candidate_vto_copy_56)) (in1 : 165888 ≤ limits (port_candidate_vcat_7)) (out : 131072 ≤ limits (port_candidate_vmm_16)) :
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
    ∃ t, Trace (model M) limits (slice body 984 8) s t := by
  let p := prepare M 256 512 s
  have initial : Trace (model M) limits (axesCode 256 512) s p.val :=
    ⟨p.property, prepare_safe M 256 512 s⟩
  have ready := prepared M 256 512 s
  let t := work M 256 512 p.val ready
  have traced : Trace (model M) limits (workCode 256 512) p.val t.val :=
    ⟨t.property, work_safe M 256 512 p.val ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 256 512).symm) (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_cp_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (normalizedGamma)
open local_triton_router_cast.SourceGraph.Graph (values scalar)

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

private def weight16 (i : Fin 32) : FP.Value .bf16 :=
  if i.val = 0 then one16 else plus16

private def FirstRow (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 32),
    s.mem "candidate_vto_copy_56" (g.val * 1024 + i.val) = bf (weight16 i)

private def Latent (s : State Word) : Prop :=
  ∀ i < 165888, i % 576 < 512 → s.mem "candidate_vcat_7" i = bf ScoreWitness.keyLatent

private theorem first_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 0)) (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) =
      normalizedGamma ∧ FP.add .ieeeValue zero32 normalizedGamma = normalizedGamma ∧
      FP.add .ieeeValue normalizedGamma zero32 = normalizedGamma ∧
      FP.cast .bf16 .ieeeValue normalizedGamma = ScoreWitness.keyLatent := by
  decide +kernel

private theorem tail_product (j : Fin 32) (off : j.val ≠ 0) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 j))
      (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) = zero32 := by
  unfold weight16
  rw [if_neg off]
  decide +kernel

/-- The first query has one unit probability and 31 positive zero probabilities. -/
theorem first_value {m n : Nat} (rest : Algebra Word)
    (probability : Values Word .bf16 [m,32]) (latent : Values Word .bf16 [32,n])
    (i : TileIndex [m,n])
    (readsProb : ∀ j : Fin 32, probability (i.1,j,PUnit.unit) = store16 (weight16 j))
    (readsLatent : ∀ j : Fin 32, latent (j,i.2.1,PUnit.unit) = store16 ScoreWitness.keyLatent) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i)) = bf ScoreWitness.keyLatent := by
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i = store32 normalizedGamma := by
    apply sparse_dot_bf16 rest (by decide : 0 < 32) probability latent i normalizedGamma _ _
      first_product.2.1 first_product.2.2.1
    · rw [readsProb, readsLatent]
      exact first_product.1
    · intro j hj
      rw [readsProb j, readsLatent j]
      exact tail_product j hj
  rw [value]
  exact congrArg bf first_product.2.2.2

def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val*512+i.2.1.val

def FirstValueRows (s : State Word) : Prop :=
  ∀ (group : Fin 8) (col : Fin 512),
    s.mem "candidate_vmm_16" (group.val * 16384 + col.val) = bf ScoreWitness.keyLatent

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 256) (colsFit : n ≤ 512)
    (weights : FirstRow s)
    (latent : Latent s)
    (group : Fin 8) (i : TileIndex [m,n]) (first : i.1.val = group.val * 32) :
    (work rest m n s axes).val.mem "candidate_vmm_16" (address i) = bf ScoreWitness.keyLatent := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_16" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 32) :
      (let a := i.1.val * 32 + l.val
       (s.mem "candidate_vto_copy_56" (a/1024%8*1024+a/32%32*32+l.val%32)).read .bf16) =
        store16 (weight16 l) := by
    let a := i.1.val * 32 + l.val
    have hgroup := group.isLt
    have hl := l.isLt
    change (s.mem "candidate_vto_copy_56" (a/1024%8*1024+a/32%32*32+l.val%32)).read .bf16 = _
    have off : a/1024%8*1024+a/32%32*32+l.val%32 = group.val * 1024 + l.val := by
      dsimp only [a]
      rw [first]
      omega
    rw [off,weights group l,read_bf]
  have rhs (l : Fin 32) :
      (let a := l.val * 512 + i.2.1.val
       (s.mem "candidate_vcat_7" (a/512%32*576+i.2.1.val%512+110592)).read .bf16) = store16 ScoreWitness.keyLatent := by
    let a := l.val * 512 + i.2.1.val
    change (s.mem "candidate_vcat_7" (a/512%32*576+i.2.1.val%512+110592)).read .bf16 = _
    rw [latent _ (by omega) (by omega),read_bf]
  apply first_value rest
  · exact lhs
  · exact rhs

attribute [local irreducible] prepare work in
theorem execute_weighted (rest : Algebra Word) (s : State Word)
    (probability : FirstRow s) (latent : Latent s) :
    ∃ t, Trace (model rest) limits (slice body 984 8) s t ∧ FirstValueRows t := by
  let a := prepare rest 256 512 s
  let axes := prepared rest 256 512 s
  let t := work rest 256 512 a.val axes
  have setup : Trace (model rest) limits (axesCode 256 512) s a.val :=
    ⟨a.property, prepare_safe rest 256 512 s⟩
  have done : Trace (model rest) limits (workCode 256 512) a.val t.val :=
    ⟨t.property, work_safe rest 256 512 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have q : FirstRow a.val := by
    intro g i
    rw [same]
    exact probability g i
  have k : Latent a.val := by
    intro i hi valid
    rw [same]
    exact latent i hi valid
  refine ⟨t.val, pin (pin (setup.concat done) (partition 256 512).symm) (exact_source), ?_⟩
  intro g c
  have gh := g.isLt
  let row : Fin 256 := ⟨g.val * 32, by omega⟩
  have read := words rest 256 512 a.val axes (by decide) (by decide) q k g (row,c,PUnit.unit) rfl
  change t.val.mem "candidate_vmm_16" (g.val * 16384 + c.val) = _
  simpa [address, row, Nat.mul_assoc] using read

#axiomsClean execute_weighted

end At984

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At984
