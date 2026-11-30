import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal13 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let vbmm_4_ptr : RegionName := "vbmm_4"
  triton {
    r13_row = tl.arange($(rows))
    r13_col = tl.arange($(cols))
    r13_lane = tl.arange($(192))
    for r13_group in range($(4)) {
      r13_left = tl.load($(input0_ptr) + (((((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) / $(192)) % $(128)) * $(768)) + ((((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) / $(24576)) % $(4)) * $(192)) + ((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) % $(192))), dtype=tl.bfloat16)
      r13_right = tl.load($(input1_ptr) + ((((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) % $(128)) * $(768)) + ((((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) / $(24576)) % $(4)) * $(192)) + (((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r13_value = tl.dot(r13_left, r13_right)
      r13_value = r13_value.to(tl.bfloat16)
      tl.store($(vbmm_4_ptr) + ((r13_group * $(16384)) + (r13_row[:, None] * $(128)) + r13_col[None, :]), r13_value)
    }
  }

theorem widthOriginal13_exact : widthOriginal13 128 128=original13 := rfl

def startOriginal13 (rows cols : Nat) := (widthOriginal13 rows cols).surfaceBody.take 3

def bodyOriginal13 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal13 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal13 (rows cols : Nat) :
    (widthOriginal13 rows cols).surfaceBody = startOriginal13 rows cols ++
      [.forRangeDyn "r13_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyOriginal13 rows cols)] := rfl

structure AxesOriginal13 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r13_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r13_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r13_lane"=some (fun i=>i.1.val)

def prepareOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal13 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal13,widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal13 rows cols (prepareOriginal13 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal13,State.setReg]

theorem safePrepareOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal13 rows cols) s := by
  simp [startOriginal13,widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal13 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal13 rows cols) (s.setReg "r13_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal13,widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal13 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 98304≤b "input0") (source1 : 98304≤b "input1") (out : 65536≤b "vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyOriginal13 rows cols) (s.setReg "r13_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal13,widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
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

theorem stableAxesOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal13 rows cols s) :
    AxesOriginal13 rows cols (workOriginal13 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal13,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal13

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate13 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r13_row = tl.arange($(rows))
    r13_col = tl.arange($(cols))
    r13_lane = tl.arange($(192))
    for r13_group in range($(4)) {
      r13_left = tl.load($(input0_ptr) + (((((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) / $(192)) % $(128)) * $(768)) + ((((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) / $(24576)) % $(4)) * $(192)) + ((((r13_group % $(4)) * $(24576)) + (r13_row[:, None] * $(192)) + r13_lane[None, :]) % $(192))), dtype=tl.bfloat16)
      r13_right = tl.load($(input1_ptr) + ((((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) % $(128)) * $(768)) + ((((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) / $(24576)) % $(4)) * $(192)) + (((((r13_group % $(4)) * $(24576)) + (r13_lane[:, None] * $(128)) + r13_col[None, :]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r13_value = tl.dot(r13_left, r13_right)
      r13_value = r13_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_4_ptr) + ((r13_group * $(16384)) + (r13_row[:, None] * $(128)) + r13_col[None, :]), r13_value)
    }
  }

theorem widthCandidate13_exact : widthCandidate13 128 128=candidate13 := rfl

def startCandidate13 (rows cols : Nat) := (widthCandidate13 rows cols).surfaceBody.take 3

def bodyCandidate13 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate13 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate13 (rows cols : Nat) :
    (widthCandidate13 rows cols).surfaceBody = startCandidate13 rows cols ++
      [.forRangeDyn "r13_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyCandidate13 rows cols)] := rfl

structure AxesCandidate13 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r13_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r13_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r13_lane"=some (fun i=>i.1.val)

def prepareCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate13 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate13,widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate13 rows cols (prepareCandidate13 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate13,State.setReg]

theorem safePrepareCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate13 rows cols) s := by
  simp [startCandidate13,widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate13 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate13 rows cols) (s.setReg "r13_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate13,widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate13 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 98304≤b "input0") (source1 : 98304≤b "input1") (out : 65536≤b "candidate_vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyCandidate13 rows cols) (s.setReg "r13_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate13,widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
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

theorem stableAxesCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate13 rows cols s) :
    AxesCandidate13 rows cols (workCandidate13 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate13,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate13

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address13 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address13_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address13 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address13 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues13 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal13 rows cols s) (b : AxesCandidate13 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<98304 → s.mem "input0" off=t.mem "input0" off) (same1 : ∀ off, off<98304 → s.mem "input1" off=t.mem "input1" off) (i : TileIndex [rows,cols]) :
    (workOriginal13 rest rows cols s group a).val.mem "vbmm_4" (address13 group i) =
      (workCandidate13 rest rows cols t group b).val.mem "candidate_vbmm_4" (address13 group i) := by
  simp only [workOriginal13,workCandidate13]
  erw [State.scatter_readback "vbmm_4" (address13 group) _ _ i (address13_injective group colsFit),
      State.scatter_readback "candidate_vbmm_4" (address13 group) _ _ i (address13_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal13 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address13 group i) :
    (workOriginal13 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal13]
  exact State.scatter_frame "vbmm_4" (address13 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate13 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate13 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address13 group i) :
    (workCandidate13 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate13]
  exact State.scatter_frame "candidate_vbmm_4" (address13 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues13
#axiomsClean matrixFrameOriginal13
#axiomsClean matrixFrameCandidate13
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written13 : RegionPair := ⟨"vbmm_4","candidate_vbmm_4",65536⟩


private theorem blockAddress13 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress13 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal13 128 128 a
  axesB : AxesCandidate13 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_4" i=b.mem "candidate_vbmm_4" i
  frameA : ∀ (r : RegionName) i, written13.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written13.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal13 prepareCandidate13 workOriginal13 workCandidate13 in
theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 98304 ≤ limits "input0") (cap_input1 : 98304 ≤ limits "input1") (cap_vbmm_4 : 65536 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 65536 ≤ limits "candidate_vbmm_4") (same0 : ∀ off, off < 98304 → s.mem "input0" off = t.mem "input0" off) (same1 : ∀ off, off < 98304 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  let a := prepareOriginal13 rest 128 128 s
  let b := prepareCandidate13 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal13 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal13 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate13 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate13 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal13
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate13
    rfl
  have axesA := preparedOriginal13 rest 128 128 s
  have axesB := preparedCandidate13 rest 128 128 t
  have progress : MatrixProgress13 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 4)
      (known : MatrixProgress13 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal13 128 128) (p.setReg "r13_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate13 128 128) (q.setReg "r13_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress13 s t (g+1) c d := by
    let c := workOriginal13 rest 128 128 p g known.axesA
    let d := workCandidate13 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal13 128 128) (p.setReg "r13_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal13 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_input0 cap_input1 cap_vbmm_4⟩
    have nextB : Trace (model rest) limits (bodyCandidate13 128 128) (q.setReg "r13_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate13 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_input0 cap_input1 cap_candidate_vbmm_4⟩
    have related0 (i : Nat) (lives : i < 98304) : p.mem "input0" i = q.mem "input0" i := by
      rw [known.frameA "input0" i (Or.inl (by decide)),known.frameB "input0" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 98304) : p.mem "input1" i = q.mem "input1" i := by
      rw [known.frameA "input1" i (Or.inl (by decide)),known.frameB "input1" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal13 rest 128 128 p g known.axesA,
      stableAxesCandidate13 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address13 g i := by unfold address13; omega
        rw [matrixFrameOriginal13 rest 128 128 p g known.axesA "vbmm_4" off (Or.inr outside),
            matrixFrameCandidate13 rest 128 128 q g known.axesB "candidate_vbmm_4" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address13 g i=off := by
          unfold address13
          have localEq := blockAddress13 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues13 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address13 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address13
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal13 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address13 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address13
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate13 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r13_group" 4
    (bodyOriginal13 128 128) (bodyCandidate13 128 128) (MatrixProgress13 s t) advance a.val b.val progress
  rw [←widthOriginal13_exact,←widthCandidate13_exact,splitOriginal13,splitCandidate13]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage13
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
