import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4Shape.AbsorbDX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 25000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def width147 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  let vmm_9_ptr : RegionName := "vmm_9"
  triton {
    r147_row = tl.arange($(rows))
    r147_col = tl.arange($(cols))
    r147_lane = tl.arange($(256))
    r147_left = tl.load($(vto_copy_31_ptr) + ((((((r147_row[:, None] * $(256)) + r147_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r147_row[:, None] * $(256)) + r147_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r147_right = tl.load($(vto_copy_ptr) + (((r147_lane[:, None] % $(256)) * $(512)) + (r147_col[None, :] % $(512))), dtype=tl.bfloat16)
    r147_value = tl.dot(r147_left, r147_right)
    r147_value = r147_value.to(tl.bfloat16)
    tl.store($(vmm_9_ptr) + ((r147_row[:, None] * $(512)) + r147_col[None, :]), r147_value)
  }

theorem width147_exact : width147 128 512=stage147 := rfl

def start147 (rows cols : Nat) := (width147 rows cols).surfaceBody.take 3

def body147 (rows cols : Nat) := (width147 rows cols).surfaceBody.drop 3

theorem split147 (rows cols : Nat) :
    (width147 rows cols).surfaceBody = start147 rows cols ++ body147 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes147 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r147_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r147_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r147_lane"=some (fun i=>i.1.val)

def prepare147 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start147 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start147,width147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem prepared147 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes147 rows cols (prepare147 rest rows cols s).val := by
  constructor <;> simp [prepare147,State.setReg]

theorem safePrepare147 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start147 rows cols) s := by
  simp [start147,width147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work147 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes147 rows cols s) :
    {t : State Word // run (model rest) (body147 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body147,width147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWork147 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes147 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 32768≤b "vto_copy_31") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm_9") :
    Safety.traceSafeList (model rest) b (body147 rows cols) s := by
  simp [body147,width147,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

attribute [local irreducible] prepare147 work147 in
theorem phase147At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤512) (source0 : 32768≤b "vto_copy_31") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm_9") :
    ∃ t, Trace (model rest) b (width147 rows cols).surfaceBody s t := by
  let init := prepare147 rest rows cols s
  let axes := prepared147 rest rows cols s
  let work := work147 rest rows cols init.val axes
  have first : Trace (model rest) b (start147 rows cols) s init.val :=
    ⟨init.property,safePrepare147 rest rows cols s b⟩
  have last : Trace (model rest) b (body147 rows cols) init.val work.val :=
    ⟨work.property,safeWork147 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [split147]
  exact ⟨work.val,first.concat last⟩

theorem phase147 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 32768≤b "vto_copy_31") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm_9") :
    ∃ t, Trace (model rest) b stage147.surfaceBody s t := by
  simpa only [width147_exact] using phase147At rest 128 512 s b (by decide) (by decide) source0 source1 out

#axiomsClean phase147
end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
