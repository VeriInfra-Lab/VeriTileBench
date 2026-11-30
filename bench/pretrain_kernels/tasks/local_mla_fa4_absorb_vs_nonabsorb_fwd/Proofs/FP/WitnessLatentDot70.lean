import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessAbsorbedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessLatentDot70
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  triton {
    r70_row = tl.arange($(rows))
    r70_col = tl.arange($(cols))
    r70_lane = tl.arange($(512))
    r70_left = tl.load($(candidate_vto_copy_27_ptr) + ((((((r70_row[:, None] * $(512)) + r70_lane[None, :]) / $(65536)) % $(8)) * $(65536)) + (((((r70_row[:, None] * $(512)) + r70_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r70_row[:, None] * $(512)) + r70_lane[None, :]) % $(512))), dtype=tl.float32)
    r70_right = tl.load($(candidate_vto_copy_28_ptr) + (((((r70_lane[:, None] * $(128)) + r70_col[None, :]) % $(128)) * $(512)) + ((((r70_lane[:, None] * $(128)) + r70_col[None, :]) / $(128)) % $(512))), dtype=tl.float32)
    r70_value = tl.dot(r70_left, r70_right)
    r70_value = r70_value.to(tl.float32)
    tl.store($(candidate_vmm_5_ptr) + ((r70_row[:, None] * $(128)) + r70_col[None, :]), r70_value)
  }

theorem code_exact : (code 1024 128).surfaceBody = ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 367).take 8) := rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r70_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r70_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r70_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤128)
    (source0 : 524288≤b "candidate_vto_copy_27") (source1 : 65536≤b "candidate_vto_copy_28") (out : 131072≤b "candidate_vmm_5") :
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


private def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val * 128 + i.2.1.val

private theorem injective_address (m n : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

def queryWordAt (i : Nat) : Cell Word :=
  fp (FP.cast .fp32 .ieeeValue (WitnessAbsorbedQuery.coefficient (decide (i % 512 = 0))))

def latentWord : Cell Word := fp (FP.cast .fp32 .ieeeValue queryWord)

theorem words (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 128)
    (query : MemoryAs s "candidate_vto_copy_27" 524288 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_28" 65536 (fun _ => latentWord))
    (i : TileIndex [m,n]) :
    (work rest m n s axes).val.mem "candidate_vmm_5" (address i) = fp scoreWord := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_5" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 512) :
      (let a := i.1.val * 512 + l.val
       (s.mem "candidate_vto_copy_27" (a/65536%8*65536+a/512%128*512+a%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue (WitnessAbsorbedQuery.coefficient (decide (l.val = 0)))) := by
    let a := i.1.val * 512 + l.val
    have row := i.1.isLt
    have lane := l.isLt
    have bounded : a/65536%8*65536+a/512%128*512+a%512 < 524288 := by omega
    change (s.mem "candidate_vto_copy_27" (a/65536%8*65536+a/512%128*512+a%512)).read .real = _
    rw [query _ bounded]
    unfold queryWordAt
    rw [read_fp]
    rw [show (a/65536%8*65536+a/512%128*512+a%512)%512 = l.val by dsimp [a]; omega]
  have rhs (l : Fin 512) :
      (let a := l.val * 128 + i.2.1.val
       (s.mem "candidate_vto_copy_28" (a%128*512+a/128%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue queryWord) := by
    let a := l.val * 128 + i.2.1.val
    have bounded : a%128*512+a/128%512 < 65536 := by omega
    change (s.mem "candidate_vto_copy_28" (a%128*512+a/128%512)).read .real = _
    rw [latent _ bounded]
    rfl
  apply congrArg (Cell.mk .real)
  apply FPWitness.candidate_score rest (show 0 < 512 by decide)
  · simpa [WitnessAbsorbedQuery.coefficient] using lhs (0 : Fin 512)
  · intro l
    let a := l.val * 128 + i.2.1.val
    change (s.mem "candidate_vto_copy_28" (i.2.1.val % 128 * 512 + a / 128 % 512)).read .real = _
    have column : a % 128 = i.2.1.val % 128 := by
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
    change (s.mem "candidate_vto_copy_27"
      (a / 65536 % 8 * 65536 + a / 512 % 128 * 512 + l.val % 512)).read .real = _
    have lane : a % 512 = l.val % 512 := by
      unfold a
      omega
    rw [← lane]
    exact read.trans (congrArg store32 widens_zero)

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 128)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_5" ∨ 131072 ≤ off) :
    (work rest m n s axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vmm_5" address _ _ r off
    (outside.imp_right fun far i _ => by
      have row := i.1.isLt
      have col := i.2.1.isLt
      unfold address
      omega) _

attribute [local irreducible] prepare work in
private theorem executeAt (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 1024)
    (query : MemoryAs s "candidate_vto_copy_27" 524288 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_28" 65536 (fun _ => latentWord))
    (queryFit : 524288 ≤ b "candidate_vto_copy_27") (latentFit : 65536 ≤ b "candidate_vto_copy_28") (outFit : 131072 ≤ b "candidate_vmm_5") :
    ∃ t, Trace (model rest) b (code rows 128).surfaceBody s t ∧
      MemoryAs t "candidate_vmm_5" (rows * 128) (fun _ => fp scoreWord) ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_5" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest rows 128 s
  let axes := prepared rest rows 128 s
  let t := work rest rows 128 a.val axes
  have first : Trace (model rest) b (start rows 128) s a.val :=
    ⟨a.property,safePrepare rest rows 128 s b⟩
  have dot : Trace (model rest) b (body rows 128) a.val t.val :=
    ⟨t.property,safeWork rest rows 128 a.val axes b rowsFit (Nat.le_refl _)
      queryFit latentFit outFit⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have q : MemoryAs a.val "candidate_vto_copy_27" 524288 queryWordAt := by
    intro i inside
    rw [same]
    exact query i inside
  have k : MemoryAs a.val "candidate_vto_copy_28" 65536 (fun _ => latentWord) := by
    intro i inside
    rw [same]
    exact latent i inside
  refine ⟨t.val, ?_, ?_, ?_⟩
  · rw [split]
    exact first.concat dot
  · exact flattenWords (rows := rows) "candidate_vmm_5" t.val (by decide : 0 < 128) (fun _ => fp scoreWord) (by
      intro i
      exact words rest rows 128 a.val axes rowsFit (Nat.le_refl _) q k i)
  · intro r off away
    exact (frame rest rows 128 a.val axes rowsFit (Nat.le_refl _) r off away).trans
      (congrFun (congrFun same r) off)

theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (query : MemoryAs s "candidate_vto_copy_27" 524288 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_28" 65536 (fun _ => latentWord))
    (queryFit : 524288 ≤ b "candidate_vto_copy_27") (latentFit : 65536 ≤ b "candidate_vto_copy_28") (outFit : 131072 ≤ b "candidate_vmm_5") :
    ∃ t, Trace (model rest) b ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 367).take 8) s t ∧
      MemoryAs t "candidate_vmm_5" 131072 (fun _ => fp scoreWord) ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_5" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  rw [← code_exact]
  exact executeAt rest b s 1024 (Nat.le_refl _) query latent queryFit latentFit outFit

#axiomsClean code_exact
#axiomsClean safeWork
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessLatentDot70
