import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessValueDot
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (store16)
open VeriTile.Triton.FP.PermutePair (Word)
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
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r64_row = tl.arange($(rows))
    r64_col = tl.arange($(cols))
    r64_lane = tl.arange($(128))
    r64_left = tl.load($(candidate_vto_copy_24_ptr) + ((((((r64_row[:, None] * $(128)) + r64_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r64_row[:, None] * $(128)) + r64_lane[None, :]) / $(128)) % $(128)) * $(128)) + (((r64_row[:, None] * $(128)) + r64_lane[None, :]) % $(128))), dtype=tl.bfloat16)
    r64_right = tl.load($(candidate_vto_copy_19_ptr) + ((((((r64_lane[:, None] * $(512)) + r64_col[None, :]) / $(512)) % $(128)) * $(512)) + (((r64_lane[:, None] * $(512)) + r64_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r64_value = tl.dot(r64_left, r64_right)
    r64_value = r64_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r64_row[:, None] * $(512)) + r64_col[None, :]), r64_value)
  }

theorem code_exact : (code 1024 512).surfaceBody = ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 335).take 8) := rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r64_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r64_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r64_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤512)
    (source0 : 131072≤b "candidate_vto_copy_24") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_4") :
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

attribute [local irreducible] prepare work in
theorem phaseAt (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤512) (source0 : 131072≤b "candidate_vto_copy_24") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t := by
  let init := prepare rest rows cols s
  let axes := prepared rest rows cols s
  let work := work rest rows cols init.val axes
  have first : Trace (model rest) b (start rows cols) s init.val :=
    ⟨init.property,safePrepare rest rows cols s b⟩
  have last : Trace (model rest) b (body rows cols) init.val work.val :=
    ⟨work.property,safeWork rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [split]
  exact ⟨work.val,first.concat last⟩

theorem phase (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "candidate_vto_copy_24") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 335).take 8) s t := by
  simpa only [code_exact] using phaseAt rest 1024 512 s b (by decide) (by decide) source0 source1 out


def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val*512+i.2.1.val

def FirstValueRows (s : State Word) : Prop :=
  ∀ (group : Fin 8) (col : Fin 512),
    s.mem "candidate_vmm_4" (group.val * 65536 + col.val) = bf queryWord

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (weights : FirstHeadRows s "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord))
    (group : Fin 8) (i : TileIndex [m,n]) (first : i.1.val = group.val * 128) :
    (work rest m n s axes).val.mem "candidate_vmm_4" (address i) = bf queryWord := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_4" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 128) :
      (let a := i.1.val * 128 + l.val
       (s.mem "candidate_vto_copy_24" (a/16384%8*16384+a/128%128*128+l.val%128)).read .bf16) =
        store16 (weight16 l) := by
    let a := i.1.val * 128 + l.val
    have hgroup := group.isLt
    have hl := l.isLt
    change (s.mem "candidate_vto_copy_24" (a/16384%8*16384+a/128%128*128+l.val%128)).read .bf16 = _
    have off : a/16384%8*16384+a/128%128*128+l.val%128 = group.val * 16384 + l.val := by
      dsimp only [a]
      rw [first]
      omega
    rw [off,weights group l,read_bf]
  have rhs (l : Fin 128) :
      (let a := l.val * 512 + i.2.1.val
       (s.mem "candidate_vto_copy_19" (a/512%128*512+i.2.1.val%512)).read .bf16) = store16 queryWord := by
    let a := l.val * 512 + i.2.1.val
    change (s.mem "candidate_vto_copy_19" (a/512%128*512+i.2.1.val%512)).read .bf16 = _
    rw [latent _ (by omega),read_bf]
  apply WitnessValueWords.first_value rest
  · exact lhs
  · exact rhs

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_4" ∨ 524288 ≤ off) :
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
    (rows cols : Nat) (rowsFit : rows ≤ 1024) (colsFit : cols ≤ 512)
    (weights : FirstHeadRows s "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord))
    (weightFit : 131072 ≤ b "candidate_vto_copy_24") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t ∧
      (∀ (group : Fin 8) (column : Fin cols), group.val * 128 < rows →
        t.mem "candidate_vmm_4" (group.val * 65536 + column.val) = bf queryWord) ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_4" ∨ 524288 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest rows cols s
  let axes := prepared rest rows cols s
  let t := work rest rows cols a.val axes
  have first : Trace (model rest) b (start rows cols) s a.val :=
    ⟨a.property,safePrepare rest rows cols s b⟩
  have dot : Trace (model rest) b (body rows cols) a.val t.val :=
    ⟨t.property,safeWork rest rows cols a.val axes b rowsFit colsFit weightFit latentFit outFit⟩
  have same : a.val.mem = s.mem := prepare_mem rest rows cols s
  have w : FirstHeadRows a.val "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)) := by
    intro g i
    rw [same]
    exact weights g i
  have v : MemoryAs a.val "candidate_vto_copy_19" 131072 (fun _ => bf queryWord) := by
    intro i inside
    rw [same]
    exact latent i inside
  refine ⟨t.val, ?_, ?_, ?_⟩
  · rw [split]
    exact first.concat dot
  · intro g col inside
    let i : TileIndex [rows,cols] := (⟨g.val * 128,inside⟩,col,PUnit.unit)
    have matched : address i = g.val * 65536 + col.val := by
      dsimp only [address,i]
      omega
    rw [← matched]
    exact words rest rows cols a.val axes rowsFit colsFit w v g i rfl
  · intro r off away
    exact (frame rest rows cols a.val axes rowsFit colsFit r off away).trans
      (congrFun (congrFun same r) off)

theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (weights : FirstHeadRows s "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord))
    (weightFit : 131072 ≤ b "candidate_vto_copy_24") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 335).take 8) s t ∧ FirstValueRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_4" ∨ 524288 ≤ off → t.mem r off = s.mem r off) := by
  obtain ⟨t, ran, words, saved⟩ := executeAt rest b s 1024 512 (Nat.le_refl _) (Nat.le_refl _)
    weights latent weightFit latentFit outFit
  refine ⟨t, ?_, fun g l => words g l (by have fits := g.isLt; omega), saved⟩
  simpa only [code_exact] using ran

#axiomsClean words
#axiomsClean execute
#axiomsClean phase

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessValueDot
