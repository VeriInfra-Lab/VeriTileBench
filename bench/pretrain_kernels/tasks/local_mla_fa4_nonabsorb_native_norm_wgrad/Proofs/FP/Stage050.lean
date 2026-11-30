import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal50 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  triton {
    r50_row = tl.arange($(rows))
    r50_col = tl.arange($(cols))
    r50_lane = tl.arange($(256))
    for r50_group in range($(1)) {
      r50_left = tl.load($(vto_copy_20_ptr) + ((((((((((r50_row[:, None] * $(256)) + r50_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r50_row[:, None] * $(256)) + r50_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r50_row[:, None] * $(256)) + r50_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r50_row[:, None] * $(256)) + r50_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r50_right = tl.load($(vto_copy_5_ptr) + ((((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) % $(128)) * $(256)) + ((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r50_value = tl.dot(r50_left, r50_right)
      r50_value = r50_value.to(tl.bfloat16)
      tl.store($(vbmm_1_ptr) + ((r50_group * $(262144)) + (r50_row[:, None] * $(1024)) + r50_col[None, :]), r50_value)
    }
  }

theorem widthOriginal50_exact : widthOriginal50 256 1024=original50 := rfl

def startOriginal50 (rows cols : Nat) := (widthOriginal50 rows cols).surfaceBody.take 3

def bodyOriginal50 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal50 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal50 (rows cols : Nat) :
    (widthOriginal50 rows cols).surfaceBody = startOriginal50 rows cols ++
      [.forRangeDyn "r50_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyOriginal50 rows cols)] := rfl

structure AxesOriginal50 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r50_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r50_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r50_lane"=some (fun i=>i.1.val)

def prepareOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal50 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal50,widthOriginal50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal50 rows cols (prepareOriginal50 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal50,State.setReg]

theorem safePrepareOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal50 rows cols) s := by
  simp [startOriginal50,widthOriginal50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal50 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal50 rows cols) (s.setReg "r50_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal50,widthOriginal50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal50 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 65536≤b "vto_copy_20") (source1 : 524288≤b "vto_copy_5") (out : 262144≤b "vbmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal50 rows cols) (s.setReg "r50_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal50,widthOriginal50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal50 rows cols s) :
    AxesOriginal50 rows cols (workOriginal50 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal50,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal50

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate50 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r50_row = tl.arange($(rows))
    r50_col = tl.arange($(cols))
    r50_lane = tl.arange($(256))
    for r50_group in range($(1)) {
      r50_left = tl.load($(candidate_vto_copy_20_ptr) + ((((((((((r50_row[:, None] * $(256)) + r50_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r50_row[:, None] * $(256)) + r50_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r50_row[:, None] * $(256)) + r50_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r50_row[:, None] * $(256)) + r50_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r50_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) % $(128)) * $(256)) + ((((r50_lane[:, None] * $(1024)) + r50_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r50_value = tl.dot(r50_left, r50_right)
      r50_value = r50_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_1_ptr) + ((r50_group * $(262144)) + (r50_row[:, None] * $(1024)) + r50_col[None, :]), r50_value)
    }
  }

theorem widthCandidate50_exact : widthCandidate50 256 1024=candidate50 := rfl

def startCandidate50 (rows cols : Nat) := (widthCandidate50 rows cols).surfaceBody.take 3

def bodyCandidate50 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate50 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate50 (rows cols : Nat) :
    (widthCandidate50 rows cols).surfaceBody = startCandidate50 rows cols ++
      [.forRangeDyn "r50_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate50 rows cols)] := rfl

structure AxesCandidate50 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r50_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r50_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r50_lane"=some (fun i=>i.1.val)

def prepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate50 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate50 rows cols (prepareCandidate50 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate50,State.setReg]

theorem safePrepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate50 rows cols) s := by
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate50 rows cols) (s.setReg "r50_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 65536≤b "candidate_vto_copy_20") (source1 : 524288≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate50 rows cols) (s.setReg "r50_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate50 rows cols s) :
    AxesCandidate50 rows cols (workCandidate50 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate50,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate50

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address50 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*262144+i.1.val*1024+i.2.1.val

theorem address50_injective {rows cols : Nat} (group : Nat) (fit : cols≤1024) :
    Function.Injective (@address50 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address50 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues50 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal50 rows cols s) (b : AxesCandidate50 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤1024)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_20" off=t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_5" off=t.mem "candidate_vto_copy_5" off) (i : TileIndex [rows,cols]) :
    (workOriginal50 rest rows cols s group a).val.mem "vbmm_1" (address50 group i) =
      (workCandidate50 rest rows cols t group b).val.mem "candidate_vbmm_1" (address50 group i) := by
  simp only [workOriginal50,workCandidate50]
  erw [State.scatter_readback "vbmm_1" (address50 group) _ _ i (address50_injective group colsFit),
      State.scatter_readback "candidate_vbmm_1" (address50 group) _ _ i (address50_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal50 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address50 group i) :
    (workOriginal50 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal50]
  exact State.scatter_frame "vbmm_1" (address50 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate50 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address50 group i) :
    (workCandidate50 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate50]
  exact State.scatter_frame "candidate_vbmm_1" (address50 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues50
#axiomsClean matrixFrameOriginal50
#axiomsClean matrixFrameCandidate50
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written50 : RegionPair := ⟨"vbmm_1","candidate_vbmm_1",262144⟩


private theorem blockAddress50 (off : Nat) (inside : off < 262144) :
    (DenseTile.matrixIndex 256 1024 off inside).1.val*1024+
      (DenseTile.matrixIndex 256 1024 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 1024 off inside

structure MatrixProgress50 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal50 256 1024 a
  axesB : AxesCandidate50 256 1024 b
  values : ∀ i, i < g*262144 → a.mem "vbmm_1" i=b.mem "candidate_vbmm_1" i
  frameA : ∀ (r : RegionName) i, written50.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written50.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal50 prepareCandidate50 workOriginal50 workCandidate50 in
theorem pairedStage50 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_20 : 65536 ≤ limits "vto_copy_20") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vto_copy_20 : 65536 ≤ limits "candidate_vto_copy_20") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_20" off = t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_5" off = t.mem "candidate_vto_copy_5" off) :
    ∃ a b, StageResult (model rest) limits original50.surfaceBody candidate50.surfaceBody written50 s t a b := by
  let a := prepareOriginal50 rest 256 1024 s
  let b := prepareCandidate50 rest 256 1024 t
  have tracedA : Trace (model rest) limits (startOriginal50 256 1024) s a.val :=
    ⟨a.property,safePrepareOriginal50 rest 256 1024 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate50 256 1024) t b.val :=
    ⟨b.property,safePrepareCandidate50 rest 256 1024 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal50
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate50
    rfl
  have axesA := preparedOriginal50 rest 256 1024 s
  have axesB := preparedCandidate50 rest 256 1024 t
  have progress : MatrixProgress50 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 1)
      (known : MatrixProgress50 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal50 256 1024) (p.setReg "r50_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate50 256 1024) (q.setReg "r50_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress50 s t (g+1) c d := by
    let c := workOriginal50 rest 256 1024 p g known.axesA
    let d := workCandidate50 rest 256 1024 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal50 256 1024) (p.setReg "r50_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal50 rest 256 1024 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_20 cap_vto_copy_5 cap_vbmm_1⟩
    have nextB : Trace (model rest) limits (bodyCandidate50 256 1024) (q.setReg "r50_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate50 rest 256 1024 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_20 cap_candidate_vto_copy_5 cap_candidate_vbmm_1⟩
    have related0 (i : Nat) (lives : i < 65536) : p.mem "vto_copy_20" i = q.mem "candidate_vto_copy_20" i := by
      rw [known.frameA "vto_copy_20" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_20" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 524288) : p.mem "vto_copy_5" i = q.mem "candidate_vto_copy_5" i := by
      rw [known.frameA "vto_copy_5" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_5" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal50 rest 256 1024 p g known.axesA,
      stableAxesCandidate50 rest 256 1024 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*262144
      · have outside (i : TileIndex [256,1024]) : off≠address50 g i := by unfold address50; omega
        rw [matrixFrameOriginal50 rest 256 1024 p g known.axesA "vbmm_1" off (Or.inr outside),
            matrixFrameCandidate50 rest 256 1024 q g known.axesB "candidate_vbmm_1" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*262144
        have localBound : localOff < 262144 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 256 1024 localOff localBound
        have address : address50 g i=off := by
          unfold address50
          have localEq := blockAddress50 localOff localBound
          change i.1.val*1024+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues50 rest 256 1024 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_1" ∨ ∀ i : TileIndex [256,1024], off≠address50 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address50
          change 262144 ≤ off at h
          omega
      exact (matrixFrameOriginal50 rest 256 1024 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_1" ∨ ∀ i : TileIndex [256,1024], off≠address50 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address50
          change 262144 ≤ off at h
          omega
      exact (matrixFrameCandidate50 rest 256 1024 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r50_group" 1
    (bodyOriginal50 256 1024) (bodyCandidate50 256 1024) (MatrixProgress50 s t) advance a.val b.val progress
  rw [←widthOriginal50_exact,←widthCandidate50_exact,splitOriginal50,splitCandidate50]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage50
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
