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

def width115 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vcat_9_ptr : RegionName := "vcat_9"
  let vmm_6_ptr : RegionName := "vmm_6"
  triton {
    r115_row = tl.arange($(rows))
    r115_col = tl.arange($(cols))
    r115_lane = tl.arange($(2048))
    r115_left = tl.load($(vcat_9_ptr) + ((((((((((r115_row[:, None] * $(2048)) + r115_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r115_row[:, None] * $(2048)) + r115_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(32768)) + (((((r115_row[:, None] * $(2048)) + r115_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r115_row[:, None] * $(2048)) + r115_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r115_row[:, None] * $(2048)) + r115_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r115_right = tl.load($(vto_copy_5_ptr) + (((r115_lane[:, None] % $(2048)) * $(512)) + (r115_col[None, :] % $(512))), dtype=tl.bfloat16)
    r115_value = tl.dot(r115_left, r115_right)
    r115_value = r115_value.to(tl.bfloat16)
    tl.store($(vmm_6_ptr) + ((r115_row[:, None] * $(512)) + r115_col[None, :]), r115_value)
  }

theorem width115_exact : width115 128 512=stage115 := rfl

def start115 (rows cols : Nat) := (width115 rows cols).surfaceBody.take 3

def body115 (rows cols : Nat) := (width115 rows cols).surfaceBody.drop 3

theorem split115 (rows cols : Nat) :
    (width115 rows cols).surfaceBody = start115 rows cols ++ body115 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes115 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r115_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r115_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r115_lane"=some (fun i=>i.1.val)

def prepare115 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start115 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start115,width115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem prepared115 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes115 rows cols (prepare115 rest rows cols s).val := by
  constructor <;> simp [prepare115,State.setReg]

theorem safePrepare115 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start115 rows cols) s := by
  simp [start115,width115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work115 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes115 rows cols s) :
    {t : State Word // run (model rest) (body115 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body115,width115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWork115 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes115 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 262144≤b "vcat_9") (source1 : 1048576≤b "vto_copy_5") (out : 65536≤b "vmm_6") :
    Safety.traceSafeList (model rest) b (body115 rows cols) s := by
  simp [body115,width115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepare115 work115 in
theorem phase115At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤512) (source0 : 262144≤b "vcat_9") (source1 : 1048576≤b "vto_copy_5") (out : 65536≤b "vmm_6") :
    ∃ t, Trace (model rest) b (width115 rows cols).surfaceBody s t := by
  let init := prepare115 rest rows cols s
  let axes := prepared115 rest rows cols s
  let work := work115 rest rows cols init.val axes
  have first : Trace (model rest) b (start115 rows cols) s init.val :=
    ⟨init.property,safePrepare115 rest rows cols s b⟩
  have last : Trace (model rest) b (body115 rows cols) init.val work.val :=
    ⟨work.property,safeWork115 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [split115]
  exact ⟨work.val,first.concat last⟩

theorem phase115 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 262144≤b "vcat_9") (source1 : 1048576≤b "vto_copy_5") (out : 65536≤b "vmm_6") :
    ∃ t, Trace (model rest) b stage115.surfaceBody s t := by
  simpa only [width115_exact] using phase115At rest 128 512 s b (by decide) (by decide) source0 source1 out

#axiomsClean phase115
end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
