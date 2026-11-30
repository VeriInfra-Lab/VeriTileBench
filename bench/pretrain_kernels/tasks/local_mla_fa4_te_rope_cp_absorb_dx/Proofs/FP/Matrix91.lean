import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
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

def width91 (rows cols : Nat) : ComputeKernel :=
  let vcat_8_ptr : RegionName := "vcat_8"
  let vmul_26_ptr : RegionName := "vmul_26"
  let vbmm_7_ptr : RegionName := "vbmm_7"
  triton {
    r91_row = tl.arange($(rows))
    r91_col = tl.arange($(cols))
    r91_lane = tl.arange($(128))
    for r91_group in range($(8)) {
      r91_left = tl.load($(vmul_26_ptr) + (((((((r91_group % $(8)) * $(16384)) + (r91_row[:, None] * $(128)) + r91_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r91_group % $(8)) * $(16384)) + (r91_row[:, None] * $(128)) + r91_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r91_group % $(8)) * $(16384)) + (r91_row[:, None] * $(128)) + r91_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r91_right = tl.load($(vcat_8_ptr) + (((((((r91_group % $(8)) * $(24576)) + (r91_col[None, :] * $(128)) + r91_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r91_group % $(8)) * $(24576)) + (r91_col[None, :] * $(128)) + r91_lane[:, None]) % $(128)) * $(192)) + (((((r91_group % $(8)) * $(24576)) + (r91_col[None, :] * $(128)) + r91_lane[:, None]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r91_value = tl.dot(r91_left, r91_right)
      r91_value = r91_value.to(tl.bfloat16)
      tl.store($(vbmm_7_ptr) + ((r91_group * $(24576)) + (r91_row[:, None] * $(192)) + r91_col[None, :]), r91_value)
    }
  }

theorem width91_exact : width91 128 192=stage91 := rfl

def start91 (rows cols : Nat) := (width91 rows cols).surfaceBody.take 3

def body91 (rows cols : Nat) : List ComputeStmt :=
  match ((width91 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem split91 (rows cols : Nat) :
    (width91 rows cols).surfaceBody = start91 rows cols ++
      [.forRangeDyn "r91_group" (.constNat 0) (.constNat 8) (.constNat 1) (body91 rows cols)] := rfl

structure Axes91 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r91_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r91_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r91_lane"=some (fun i=>i.1.val)

def prepare91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start91 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start91,width91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem prepared91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes91 rows cols (prepare91 rest rows cols s).val := by
  constructor <;> simp [prepare91,State.setReg]

theorem safePrepare91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start91 rows cols) s := by
  simp [start91,width91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes91 rows cols s) :
    {t : State Word // run (model rest) (body91 rows cols) (s.setReg "r91_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body91,width91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWork91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes91 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "vmul_26") (source1 : 196608≤b "vcat_8") (out : 196608≤b "vbmm_7") :
    Safety.traceSafeList (model rest) b (body91 rows cols) (s.setReg "r91_group" .nat [] (fun _=>group)) := by
  simp [body91,width91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxes91 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes91 rows cols s) :
    Axes91 rows cols (work91 rest rows cols s group axes).val := by
  constructor <;> simp [work91,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepare91 work91 in
theorem phase91At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤192) (source0 : 131072≤b "vmul_26") (source1 : 196608≤b "vcat_8") (out : 196608≤b "vbmm_7") :
    ∃ t, Trace (model rest) b (width91 rows cols).surfaceBody s t := by
  let init := prepare91 rest rows cols s
  have first : Trace (model rest) b (start91 rows cols) s init.val :=
    ⟨init.property,safePrepare91 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<8) (axes : Axes91 rows cols a) :
      ∃ t, Trace (model rest) b (body91 rows cols) (a.setReg "r91_group" .nat [] (fun _=>group)) t ∧ Axes91 rows cols t := by
    let work := work91 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWork91 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxes91 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (model rest) b "r91_group" 8 (body91 rows cols) (Axes91 rows cols) each init.val (prepared91 rest rows cols s)
  rw [split91]
  exact ⟨t,first.concat body⟩

theorem phase91 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "vmul_26") (source1 : 196608≤b "vcat_8") (out : 196608≤b "vbmm_7") :
    ∃ t, Trace (model rest) b stage91.surfaceBody s t := by
  simpa only [width91_exact] using phase91At rest 128 192 s b (by decide) (by decide) source0 source1 out

#axiomsClean phase91
end
end VeriTile.Triton.FP.FA4Shape.AbsorbDX
