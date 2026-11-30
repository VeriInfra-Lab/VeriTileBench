import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.FirstCandidateValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (model arithmetic bf MemoryAs read_bf sparse_dot_bf16)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (normalizedGamma)
open CandidateFirstRow (FirstRow weight16)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(48))
    r75_left = tl.load($(candidate_vto_copy_32_ptr) + ((((((r75_row[:, None] * $(48)) + r75_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + (((((r75_row[:, None] * $(48)) + r75_lane[None, :]) / $(48)) % $(48)) * $(48)) + (((r75_row[:, None] * $(48)) + r75_lane[None, :]) % $(48))), dtype=tl.bfloat16)
    r75_right = tl.load($(candidate_vto_copy_23_ptr) + ((((((r75_lane[:, None] * $(512)) + r75_col[None, :]) / $(512)) % $(48)) * $(512)) + (((r75_lane[:, None] * $(512)) + r75_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r75_value = tl.dot(r75_left, r75_right)
    r75_value = r75_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r75_row[:, None] * $(512)) + r75_col[None, :]), r75_value)
  }

theorem source (shifted : Bool) :
    (code 384 512).surfaceBody = ((SourceLayout.candidateBody shifted).drop 390).take 8 := by
  cases shifted <;> rfl

private theorem first_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 0)) (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) =
      normalizedGamma ∧ FP.add .ieeeValue zero32 normalizedGamma = normalizedGamma ∧
      FP.add .ieeeValue normalizedGamma zero32 = normalizedGamma ∧
      FP.cast .bf16 .ieeeValue normalizedGamma = ScoreWitness.keyLatent := by
  decide +kernel

private theorem tail_product (j : Fin 48) (off : j.val ≠ 0) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 j))
      (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) = zero32 := by
  unfold weight16
  rw [if_neg off]
  decide +kernel

/-- The first query has one unit probability and 47 positive zero probabilities. -/
theorem first_value {m n : Nat} (rest : Algebra Word)
    (probability : Values Word .bf16 [m,48]) (latent : Values Word .bf16 [48,n])
    (i : TileIndex [m,n])
    (readsProb : ∀ j : Fin 48, probability (i.1,j,PUnit.unit) = store16 (weight16 j))
    (readsLatent : ∀ j : Fin 48, latent (j,i.2.1,PUnit.unit) = store16 ScoreWitness.keyLatent) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i)) = bf ScoreWitness.keyLatent := by
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i = store32 normalizedGamma := by
    apply sparse_dot_bf16 rest (by decide : 0 < 48) probability latent i normalizedGamma _ _
      first_product.2.1 first_product.2.2.1
    · rw [readsProb, readsLatent]
      exact first_product.1
    · intro j hj
      rw [readsProb j, readsLatent j]
      exact tail_product j hj
  rw [value]
  exact congrArg bf first_product.2.2.2

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r75_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [48] "r75_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

theorem safePrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤384) (colsFit : cols≤512)
    (source0 : 18432≤b "candidate_vto_copy_32") (source1 : 65536≤b "candidate_vto_copy_23") (out : 196608≤b "candidate_vmm_4") :
    Safety.traceSafeList (model rest) b (body rows cols) s := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val*512+i.2.1.val

def FirstValueRows (s : State Word) : Prop :=
  ∀ (group : Fin 8) (col : Fin 512),
    s.mem "candidate_vmm_4" (group.val * 24576 + col.val) = bf ScoreWitness.keyLatent

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 384) (colsFit : n ≤ 512)
    (weights : FirstRow s "candidate_vto_copy_32" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent))
    (group : Fin 8) (i : TileIndex [m,n]) (first : i.1.val = group.val * 48) :
    (work rest m n s axes).val.mem "candidate_vmm_4" (address i) = bf ScoreWitness.keyLatent := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_4" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 48) :
      (let a := i.1.val * 48 + l.val
       (s.mem "candidate_vto_copy_32" (a/2304%8*2304+a/48%48*48+l.val%48)).read .bf16) =
        store16 (weight16 l) := by
    let a := i.1.val * 48 + l.val
    have hgroup := group.isLt
    have hl := l.isLt
    change (s.mem "candidate_vto_copy_32" (a/2304%8*2304+a/48%48*48+l.val%48)).read .bf16 = _
    have off : a/2304%8*2304+a/48%48*48+l.val%48 = group.val * 2304 + l.val := by
      dsimp only [a]
      rw [first]
      omega
    rw [off,weights group l,read_bf]
  have rhs (l : Fin 48) :
      (let a := l.val * 512 + i.2.1.val
       (s.mem "candidate_vto_copy_23" (a/512%48*512+i.2.1.val%512)).read .bf16) = store16 ScoreWitness.keyLatent := by
    let a := l.val * 512 + i.2.1.val
    change (s.mem "candidate_vto_copy_23" (a/512%48*512+i.2.1.val%512)).read .bf16 = _
    rw [latent _ (by omega),read_bf]
  apply first_value rest
  · exact lhs
  · exact rhs

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 384) (colsFit : n ≤ 512)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_4" ∨ 196608 ≤ off) :
    (work rest m n s axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vmm_4" address _ _ r off
    (outside.imp_right fun far i _ => by
      have row := i.1.isLt
      have col := i.2.1.isLt
      unfold address
      omega) _

attribute [local irreducible] prepare work in
private theorem executeAt (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (rows cols : Nat) (rowsFit : rows ≤ 384) (colsFit : cols ≤ 512)
    (weights : FirstRow s "candidate_vto_copy_32" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 18432 ≤ b "candidate_vto_copy_32") (latentFit : 65536 ≤ b "candidate_vto_copy_23")
    (outFit : 196608 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t ∧
      (∀ (group : Fin 8) (column : Fin cols), group.val * 48 < rows →
        t.mem "candidate_vmm_4" (group.val * 24576 + column.val) = bf ScoreWitness.keyLatent) ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_4" ∨ 196608 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest rows cols s
  let axes := prepared rest rows cols s
  let t := work rest rows cols a.val axes
  have first : Trace (model rest) b (start rows cols) s a.val :=
    ⟨a.property,safePrepare rest rows cols s b⟩
  have dot : Trace (model rest) b (body rows cols) a.val t.val :=
    ⟨t.property,safeWork rest rows cols a.val axes b rowsFit colsFit weightFit latentFit outFit⟩
  have same : a.val.mem = s.mem := prepare_mem rest rows cols s
  have w : FirstRow a.val "candidate_vto_copy_32" 8 (fun j => bf (weight16 j)) := by
    intro g i
    rw [same]
    exact weights g i
  have v : MemoryAs a.val "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent) := by
    intro i inside
    rw [same]
    exact latent i inside
  refine ⟨t.val, ?_, ?_, ?_⟩
  · rw [split]
    exact first.concat dot
  · intro g col inside
    let i : TileIndex [rows,cols] := (⟨g.val * 48,inside⟩,col,PUnit.unit)
    have matched : address i = g.val * 24576 + col.val := by
      dsimp only [address,i]
      omega
    rw [← matched]
    exact words rest rows cols a.val axes rowsFit colsFit w v g i rfl
  · intro r off away
    exact (frame rest rows cols a.val axes rowsFit colsFit r off away).trans
      (congrFun (congrFun same r) off)

theorem execute (rest : Algebra Word) (shifted : Bool) (b : RegionName → Nat) (s : State Word)
    (weights : FirstRow s "candidate_vto_copy_32" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent))
    (weightFit : 18432 ≤ b "candidate_vto_copy_32") (latentFit : 65536 ≤ b "candidate_vto_copy_23")
    (outFit : 196608 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b ((SourceLayout.candidateBody shifted).drop 390 |>.take 8) s t ∧ FirstValueRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_4" ∨ 196608 ≤ off → t.mem r off = s.mem r off) := by
  obtain ⟨t, ran, words, saved⟩ := executeAt rest b s 384 512 (Nat.le_refl _) (Nat.le_refl _)
    weights latent weightFit latentFit outFit
  refine ⟨t, ?_, fun g l => words g l (by have fits := g.isLt; omega), saved⟩
  exact TraceSources.pin ran (source shifted)


#axiomsClean source
#axiomsClean first_value
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.FirstCandidateValues
