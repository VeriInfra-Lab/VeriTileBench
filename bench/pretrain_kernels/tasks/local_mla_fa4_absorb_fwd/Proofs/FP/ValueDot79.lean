import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ValueDot79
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
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  triton {
    r79_row = tl.arange($(rows))
    r79_col = tl.arange($(cols))
    r79_lane = tl.arange($(128))
    r79_left = tl.load($(candidate_vto_copy_29_ptr) + ((((((r79_row[:, None] * $(128)) + r79_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r79_row[:, None] * $(128)) + r79_lane[None, :]) / $(128)) % $(128)) * $(128)) + (((r79_row[:, None] * $(128)) + r79_lane[None, :]) % $(128))), dtype=tl.bfloat16)
    r79_right = tl.load($(candidate_vto_copy_19_ptr) + ((((((r79_lane[:, None] * $(512)) + r79_col[None, :]) / $(512)) % $(128)) * $(512)) + (((r79_lane[:, None] * $(512)) + r79_col[None, :]) % $(512)) + $(65536)), dtype=tl.bfloat16)
    r79_value = tl.dot(r79_left, r79_right)
    r79_value = r79_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_6_ptr) + ((r79_row[:, None] * $(512)) + r79_col[None, :]), r79_value)
  }

theorem code_exact : (code 1024 512).surfaceBody = ((Kernels.candidate.surfaceBody.drop 418).take 8) := rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++ body rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r79_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r79_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r79_lane"=some (fun i=>i.1.val)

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
    (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_6") :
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
    (rowsFit : rows≤1024) (colsFit : cols≤512) (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_6") :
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
    (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 131072≤b "candidate_vto_copy_19") (out : 524288≤b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 418).take 8) s t := by
  simpa only [code_exact] using phaseAt rest 1024 512 s b (by decide) (by decide) source0 source1 out


private def address (m n : Nat) (i : TileIndex [m,n]) := i.1.val*512+i.2.1.val

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 1024) (colsFit : n ≤ 512)
    (r : RegionName) (off : Nat) (outside : r ≠ "candidate_vmm_6" ∨ 524288 ≤ off) :
    (work rest m n s axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vmm_6" (address m n) _ _ r off
    (outside.imp_right fun far i _ => by
      have row := i.1.isLt
      have col := i.2.1.isLt
      unfold address
      omega) _

attribute [local irreducible] prepare work in
private theorem executeAt (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (rows cols : Nat) (rowsFit : rows ≤ 1024) (colsFit : cols ≤ 512)
    (weightFit : 131072 ≤ b "candidate_vto_copy_29") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_6" ∨ 524288 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest rows cols s
  let axes := prepared rest rows cols s
  let t := work rest rows cols a.val axes
  have first : Trace (model rest) b (start rows cols) s a.val :=
    ⟨a.property,safePrepare rest rows cols s b⟩
  have dot : Trace (model rest) b (body rows cols) a.val t.val :=
    ⟨t.property,safeWork rest rows cols a.val axes b rowsFit colsFit weightFit latentFit outFit⟩
  have same : a.val.mem = s.mem := prepare_mem rest rows cols s
  refine ⟨t.val, ?_, ?_⟩
  · rw [split]
    exact first.concat dot
  · intro r off away
    exact (frame rest rows cols a.val axes rowsFit colsFit r off away).trans
      (congrFun (congrFun same r) off)

theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (weightFit : 131072 ≤ b "candidate_vto_copy_29") (latentFit : 131072 ≤ b "candidate_vto_copy_19")
    (outFit : 524288 ≤ b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 418).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vmm_6" ∨ 524288 ≤ off → t.mem r off = s.mem r off) := by
  simpa only [code_exact] using executeAt rest b s 1024 512 (Nat.le_refl _) (Nat.le_refl _)
    weightFit latentFit outFit

#axiomsClean execute
#axiomsClean phase

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ValueDot79
