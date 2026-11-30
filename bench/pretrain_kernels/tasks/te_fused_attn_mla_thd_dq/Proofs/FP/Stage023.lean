import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal23 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r23_row = tl.arange($(rows))
    r23_col = tl.arange($(cols))
    r23_lane = tl.arange($(128))
    for r23_group in range($(4)) {
      r23_left = tl.load($(vmul_1_ptr) + (((((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r23_right = tl.load($(input1_ptr) + ((((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) % $(128)) * $(768)) + ((((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) / $(24576)) % $(4)) * $(192)) + (((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r23_value = tl.dot(r23_left, r23_right)
      r23_value = r23_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r23_group * $(24576)) + (r23_row[:, None] * $(192)) + r23_col[None, :]), r23_value)
    }
  }

theorem widthOriginal23_exact : widthOriginal23 128 192=original23 := rfl

def startOriginal23 (rows cols : Nat) := (widthOriginal23 rows cols).surfaceBody.take 3

def bodyOriginal23 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal23 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal23 (rows cols : Nat) :
    (widthOriginal23 rows cols).surfaceBody = startOriginal23 rows cols ++
      [.forRangeDyn "r23_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyOriginal23 rows cols)] := rfl

structure AxesOriginal23 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r23_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r23_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r23_lane"=some (fun i=>i.1.val)

def prepareOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal23 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal23,widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal23 rows cols (prepareOriginal23 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal23,State.setReg]

theorem safePrepareOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal23 rows cols) s := by
  simp [startOriginal23,widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal23 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal23 rows cols) (s.setReg "r23_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal23,widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal23 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<4)
    (source0 : 65536≤b "vmul_1") (source1 : 98304≤b "input1") (out : 98304≤b "vbmm_3") :
    Safety.traceSafeList (model rest) b (bodyOriginal23 rows cols) (s.setReg "r23_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal23,widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal23 rows cols s) :
    AxesOriginal23 rows cols (workOriginal23 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal23,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal23

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate23 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r23_row = tl.arange($(rows))
    r23_col = tl.arange($(cols))
    r23_lane = tl.arange($(128))
    for r23_group in range($(4)) {
      r23_left = tl.load($(candidate_vmul_1_ptr) + (((((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r23_group % $(4)) * $(16384)) + (r23_row[:, None] * $(128)) + r23_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r23_right = tl.load($(input1_ptr) + ((((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) % $(128)) * $(768)) + ((((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) / $(24576)) % $(4)) * $(192)) + (((((r23_group % $(4)) * $(24576)) + (r23_col[None, :] * $(128)) + r23_lane[:, None]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r23_value = tl.dot(r23_left, r23_right)
      r23_value = r23_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r23_group * $(24576)) + (r23_row[:, None] * $(192)) + r23_col[None, :]), r23_value)
    }
  }

theorem widthCandidate23_exact : widthCandidate23 128 192=candidate23 := rfl

def startCandidate23 (rows cols : Nat) := (widthCandidate23 rows cols).surfaceBody.take 3

def bodyCandidate23 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate23 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate23 (rows cols : Nat) :
    (widthCandidate23 rows cols).surfaceBody = startCandidate23 rows cols ++
      [.forRangeDyn "r23_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyCandidate23 rows cols)] := rfl

structure AxesCandidate23 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r23_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r23_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r23_lane"=some (fun i=>i.1.val)

def prepareCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate23 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate23,widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate23 rows cols (prepareCandidate23 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate23,State.setReg]

theorem safePrepareCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate23 rows cols) s := by
  simp [startCandidate23,widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate23 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate23 rows cols) (s.setReg "r23_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate23,widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate23 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<4)
    (source0 : 65536≤b "candidate_vmul_1") (source1 : 98304≤b "input1") (out : 98304≤b "candidate_vbmm_3") :
    Safety.traceSafeList (model rest) b (bodyCandidate23 rows cols) (s.setReg "r23_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate23,widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate23 rows cols s) :
    AxesCandidate23 rows cols (workCandidate23 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate23,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate23

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address23 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*192+i.2.1.val

theorem address23_injective {rows cols : Nat} (group : Nat) (fit : cols≤192) :
    Function.Injective (@address23 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address23 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues23 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal23 rows cols s) (b : AxesCandidate23 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤192)
    (same0 : ∀ off, off<65536 → s.mem "vmul_1" off=t.mem "candidate_vmul_1" off) (same1 : ∀ off, off<98304 → s.mem "input1" off=t.mem "input1" off) (i : TileIndex [rows,cols]) :
    (workOriginal23 rest rows cols s group a).val.mem "vbmm_3" (address23 group i) =
      (workCandidate23 rest rows cols t group b).val.mem "candidate_vbmm_3" (address23 group i) := by
  simp only [workOriginal23,workCandidate23]
  erw [State.scatter_readback "vbmm_3" (address23 group) _ _ i (address23_injective group colsFit),
      State.scatter_readback "candidate_vbmm_3" (address23 group) _ _ i (address23_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal23 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address23 group i) :
    (workOriginal23 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal23]
  exact State.scatter_frame "vbmm_3" (address23 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate23 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate23 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address23 group i) :
    (workCandidate23 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate23]
  exact State.scatter_frame "candidate_vbmm_3" (address23 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues23
#axiomsClean matrixFrameOriginal23
#axiomsClean matrixFrameCandidate23
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written23 : RegionPair := ⟨"vbmm_3","candidate_vbmm_3",98304⟩


private theorem blockAddress23 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 128 192 off inside).1.val*192+
      (DenseTile.matrixIndex 128 192 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 192 off inside

structure MatrixProgress23 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal23 128 192 a
  axesB : AxesCandidate23 128 192 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_3" i=b.mem "candidate_vbmm_3" i
  frameA : ∀ (r : RegionName) i, written23.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written23.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal23 prepareCandidate23 workOriginal23 workCandidate23 in
theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_1 : 65536 ≤ limits "vmul_1") (cap_input1 : 98304 ≤ limits "input1") (cap_candidate_vmul_1 : 65536 ≤ limits "candidate_vmul_1") (cap_vbmm_3 : 98304 ≤ limits "vbmm_3") (cap_candidate_vbmm_3 : 98304 ≤ limits "candidate_vbmm_3") (same0 : ∀ off, off < 65536 → s.mem "vmul_1" off = t.mem "candidate_vmul_1" off) (same1 : ∀ off, off < 98304 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody written23 s t a b := by
  let a := prepareOriginal23 rest 128 192 s
  let b := prepareCandidate23 rest 128 192 t
  have tracedA : Trace (model rest) limits (startOriginal23 128 192) s a.val :=
    ⟨a.property,safePrepareOriginal23 rest 128 192 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate23 128 192) t b.val :=
    ⟨b.property,safePrepareCandidate23 rest 128 192 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal23
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate23
    rfl
  have axesA := preparedOriginal23 rest 128 192 s
  have axesB := preparedCandidate23 rest 128 192 t
  have progress : MatrixProgress23 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 4)
      (known : MatrixProgress23 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal23 128 192) (p.setReg "r23_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate23 128 192) (q.setReg "r23_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress23 s t (g+1) c d := by
    let c := workOriginal23 rest 128 192 p g known.axesA
    let d := workCandidate23 rest 128 192 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal23 128 192) (p.setReg "r23_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal23 rest 128 192 p g known.axesA limits (by decide) (by decide) inside cap_vmul_1 cap_input1 cap_vbmm_3⟩
    have nextB : Trace (model rest) limits (bodyCandidate23 128 192) (q.setReg "r23_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate23 rest 128 192 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vmul_1 cap_input1 cap_candidate_vbmm_3⟩
    have related0 (i : Nat) (lives : i < 65536) : p.mem "vmul_1" i = q.mem "candidate_vmul_1" i := by
      rw [known.frameA "vmul_1" i (Or.inl (by decide)),known.frameB "candidate_vmul_1" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 98304) : p.mem "input1" i = q.mem "input1" i := by
      rw [known.frameA "input1" i (Or.inl (by decide)),known.frameB "input1" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal23 rest 128 192 p g known.axesA,
      stableAxesCandidate23 rest 128 192 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [128,192]) : off≠address23 g i := by unfold address23; omega
        rw [matrixFrameOriginal23 rest 128 192 p g known.axesA "vbmm_3" off (Or.inr outside),
            matrixFrameCandidate23 rest 128 192 q g known.axesB "candidate_vbmm_3" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 192 localOff localBound
        have address : address23 g i=off := by
          unfold address23
          have localEq := blockAddress23 localOff localBound
          change i.1.val*192+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues23 rest 128 192 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_3" ∨ ∀ i : TileIndex [128,192], off≠address23 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address23
          change 98304 ≤ off at h
          omega
      exact (matrixFrameOriginal23 rest 128 192 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [128,192], off≠address23 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address23
          change 98304 ≤ off at h
          omega
      exact (matrixFrameCandidate23 rest 128 192 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r23_group" 4
    (bodyOriginal23 128 192) (bodyCandidate23 128 192) (MatrixProgress23 s t) advance a.val b.val progress
  rw [←widthOriginal23_exact,←widthCandidate23_exact,splitOriginal23,splitCandidate23]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage23
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
