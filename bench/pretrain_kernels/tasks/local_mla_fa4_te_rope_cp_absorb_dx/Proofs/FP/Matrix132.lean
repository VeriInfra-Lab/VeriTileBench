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

def width132 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vcat_10_ptr : RegionName := "vcat_10"
  let vmm_8_ptr : RegionName := "vmm_8"
  triton {
    r132_row = tl.arange($(rows))
    r132_col = tl.arange($(cols))
    r132_lane = tl.arange($(1536))
    r132_left = tl.load($(vcat_10_ptr) + ((((((((((r132_row[:, None] * $(1536)) + r132_lane[None, :]) / $(1536)) % $(128)) * $(1536)) + (((r132_row[:, None] * $(1536)) + r132_lane[None, :]) % $(1536))) / $(192)) % $(8)) * $(24576)) + (((((r132_row[:, None] * $(1536)) + r132_lane[None, :]) / $(1536)) % $(128)) * $(192)) + (((((((r132_row[:, None] * $(1536)) + r132_lane[None, :]) / $(1536)) % $(128)) * $(1536)) + (((r132_row[:, None] * $(1536)) + r132_lane[None, :]) % $(1536))) % $(192))), dtype=tl.bfloat16)
    r132_right = tl.load($(vto_copy_2_ptr) + (((r132_lane[:, None] % $(1536)) * $(256)) + (r132_col[None, :] % $(256))), dtype=tl.bfloat16)
    r132_value = tl.dot(r132_left, r132_right)
    r132_value = r132_value.to(tl.bfloat16)
    tl.store($(vmm_8_ptr) + ((r132_row[:, None] * $(256)) + r132_col[None, :]), r132_value)
  }

theorem width132_exact : width132 128 256=stage132 := rfl

def start132 (rows cols : Nat) := (width132 rows cols).surfaceBody.take 3

def body132 (rows cols : Nat) := (width132 rows cols).surfaceBody.drop 3

theorem split132 (rows cols : Nat) :
    (width132 rows cols).surfaceBody = start132 rows cols ++ body132 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes132 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r132_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r132_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1536] "r132_lane"=some (fun i=>i.1.val)

def prepare132 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start132 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start132,width132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem prepared132 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes132 rows cols (prepare132 rest rows cols s).val := by
  constructor <;> simp [prepare132,State.setReg]

theorem safePrepare132 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start132 rows cols) s := by
  simp [start132,width132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work132 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes132 rows cols s) :
    {t : State Word // run (model rest) (body132 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body132,width132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWork132 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes132 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256)
    (source0 : 196608≤b "vcat_10") (source1 : 393216≤b "vto_copy_2") (out : 32768≤b "vmm_8") :
    Safety.traceSafeList (model rest) b (body132 rows cols) s := by
  simp [body132,width132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepare132 work132 in
theorem phase132At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤256) (source0 : 196608≤b "vcat_10") (source1 : 393216≤b "vto_copy_2") (out : 32768≤b "vmm_8") :
    ∃ t, Trace (model rest) b (width132 rows cols).surfaceBody s t := by
  let init := prepare132 rest rows cols s
  let axes := prepared132 rest rows cols s
  let work := work132 rest rows cols init.val axes
  have first : Trace (model rest) b (start132 rows cols) s init.val :=
    ⟨init.property,safePrepare132 rest rows cols s b⟩
  have last : Trace (model rest) b (body132 rows cols) init.val work.val :=
    ⟨work.property,safeWork132 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [split132]
  exact ⟨work.val,first.concat last⟩

theorem phase132 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 196608≤b "vcat_10") (source1 : 393216≤b "vto_copy_2") (out : 32768≤b "vmm_8") :
    ∃ t, Trace (model rest) b stage132.surfaceBody s t := by
  simpa only [width132_exact] using phase132At rest 128 256 s b (by decide) (by decide) source0 source1 out

#axiomsClean phase132
end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
