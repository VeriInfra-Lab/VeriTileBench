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

def width131 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vcat_11_ptr : RegionName := "vcat_11"
  let vmm_7_ptr : RegionName := "vmm_7"
  triton {
    r131_row = tl.arange($(rows))
    r131_col = tl.arange($(cols))
    r131_lane = tl.arange($(576))
    r131_left = tl.load($(vcat_11_ptr) + ((((((r131_row[:, None] * $(576)) + r131_lane[None, :]) / $(576)) % $(128)) * $(576)) + (((r131_row[:, None] * $(576)) + r131_lane[None, :]) % $(576))), dtype=tl.bfloat16)
    r131_right = tl.load($(vto_copy_3_ptr) + (((r131_lane[:, None] % $(576)) * $(512)) + (r131_col[None, :] % $(512))), dtype=tl.bfloat16)
    r131_value = tl.dot(r131_left, r131_right)
    r131_value = r131_value.to(tl.bfloat16)
    tl.store($(vmm_7_ptr) + ((r131_row[:, None] * $(512)) + r131_col[None, :]), r131_value)
  }

theorem width131_exact : width131 128 512=stage131 := rfl

def start131 (rows cols : Nat) := (width131 rows cols).surfaceBody.take 3

def body131 (rows cols : Nat) := (width131 rows cols).surfaceBody.drop 3

theorem split131 (rows cols : Nat) :
    (width131 rows cols).surfaceBody = start131 rows cols ++ body131 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes131 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r131_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r131_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [576] "r131_lane"=some (fun i=>i.1.val)

def prepare131 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start131 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start131,width131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem prepared131 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes131 rows cols (prepare131 rest rows cols s).val := by
  constructor <;> simp [prepare131,State.setReg]

theorem safePrepare131 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start131 rows cols) s := by
  simp [start131,width131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work131 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes131 rows cols s) :
    {t : State Word // run (model rest) (body131 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body131,width131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWork131 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes131 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 73728≤b "vcat_11") (source1 : 294912≤b "vto_copy_3") (out : 65536≤b "vmm_7") :
    Safety.traceSafeList (model rest) b (body131 rows cols) s := by
  simp [body131,width131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepare131 work131 in
theorem phase131At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤512) (source0 : 73728≤b "vcat_11") (source1 : 294912≤b "vto_copy_3") (out : 65536≤b "vmm_7") :
    ∃ t, Trace (model rest) b (width131 rows cols).surfaceBody s t := by
  let init := prepare131 rest rows cols s
  let axes := prepared131 rest rows cols s
  let work := work131 rest rows cols init.val axes
  have first : Trace (model rest) b (start131 rows cols) s init.val :=
    ⟨init.property,safePrepare131 rest rows cols s b⟩
  have last : Trace (model rest) b (body131 rows cols) init.val work.val :=
    ⟨work.property,safeWork131 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [split131]
  exact ⟨work.val,first.concat last⟩

theorem phase131 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 73728≤b "vcat_11") (source1 : 294912≤b "vto_copy_3") (out : 65536≤b "vmm_7") :
    ∃ t, Trace (model rest) b stage131.surfaceBody s t := by
  simpa only [width131_exact] using phase131At rest 128 512 s b (by decide) (by decide) source0 source1 out

#axiomsClean phase131
end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
