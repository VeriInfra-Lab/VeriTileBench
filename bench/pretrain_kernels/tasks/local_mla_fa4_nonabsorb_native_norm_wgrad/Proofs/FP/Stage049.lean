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

def widthOriginal49 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r49_row = tl.arange($(rows))
    r49_col = tl.arange($(cols))
    r49_lane = tl.arange($(256))
    for r49_group in range($(1)) {
      r49_left = tl.load($(vto_copy_20_ptr) + ((((((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r49_right = tl.load($(vto_copy_5_ptr) + ((((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) % $(128)) * $(256)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r49_value = tl.dot(r49_left, r49_right)
      r49_value = r49_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r49_group * $(262144)) + (r49_row[:, None] * $(1024)) + r49_col[None, :]), r49_value)
    }
  }

theorem widthOriginal49_exact : widthOriginal49 256 1024=original49 := rfl

def startOriginal49 (rows cols : Nat) := (widthOriginal49 rows cols).surfaceBody.take 3

def bodyOriginal49 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal49 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal49 (rows cols : Nat) :
    (widthOriginal49 rows cols).surfaceBody = startOriginal49 rows cols ++
      [.forRangeDyn "r49_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyOriginal49 rows cols)] := rfl

structure AxesOriginal49 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r49_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r49_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r49_lane"=some (fun i=>i.1.val)

def prepareOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal49 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal49,widthOriginal49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal49 rows cols (prepareOriginal49 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal49,State.setReg]

theorem safePrepareOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal49 rows cols) s := by
  simp [startOriginal49,widthOriginal49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal49 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal49,widthOriginal49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal49 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 65536≤b "vto_copy_20") (source1 : 524288≤b "vto_copy_5") (out : 262144≤b "vbmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal49,widthOriginal49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal49 rows cols s) :
    AxesOriginal49 rows cols (workOriginal49 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal49,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal49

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

def widthCandidate49 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  triton {
    r49_row = tl.arange($(rows))
    r49_col = tl.arange($(cols))
    r49_lane = tl.arange($(256))
    for r49_group in range($(1)) {
      r49_left = tl.load($(candidate_vto_copy_20_ptr) + ((((((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r49_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) % $(128)) * $(256)) + ((((r49_lane[:, None] * $(1024)) + r49_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r49_value = tl.dot(r49_left, r49_right)
      r49_value = r49_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_ptr) + ((r49_group * $(262144)) + (r49_row[:, None] * $(1024)) + r49_col[None, :]), r49_value)
    }
  }

theorem widthCandidate49_exact : widthCandidate49 256 1024=candidate49 := rfl

def startCandidate49 (rows cols : Nat) := (widthCandidate49 rows cols).surfaceBody.take 3

def bodyCandidate49 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate49 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate49 (rows cols : Nat) :
    (widthCandidate49 rows cols).surfaceBody = startCandidate49 rows cols ++
      [.forRangeDyn "r49_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate49 rows cols)] := rfl

structure AxesCandidate49 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r49_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r49_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r49_lane"=some (fun i=>i.1.val)

def prepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate49 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate49 rows cols (prepareCandidate49 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate49,State.setReg]

theorem safePrepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate49 rows cols) s := by
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 65536≤b "candidate_vto_copy_20") (source1 : 524288≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate49 rows cols s) :
    AxesCandidate49 rows cols (workCandidate49 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate49,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate49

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

def address49 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*262144+i.1.val*1024+i.2.1.val

theorem address49_injective {rows cols : Nat} (group : Nat) (fit : cols≤1024) :
    Function.Injective (@address49 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address49 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues49 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal49 rows cols s) (b : AxesCandidate49 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤1024)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_20" off=t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_5" off=t.mem "candidate_vto_copy_5" off) (i : TileIndex [rows,cols]) :
    (workOriginal49 rest rows cols s group a).val.mem "vbmm" (address49 group i) =
      (workCandidate49 rest rows cols t group b).val.mem "candidate_vbmm" (address49 group i) := by
  simp only [workOriginal49,workCandidate49]
  erw [State.scatter_readback "vbmm" (address49 group) _ _ i (address49_injective group colsFit),
      State.scatter_readback "candidate_vbmm" (address49 group) _ _ i (address49_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal49 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm" ∨ ∀ i : TileIndex [rows,cols], off≠address49 group i) :
    (workOriginal49 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal49]
  exact State.scatter_frame "vbmm" (address49 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate49 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm" ∨ ∀ i : TileIndex [rows,cols], off≠address49 group i) :
    (workCandidate49 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate49]
  exact State.scatter_frame "candidate_vbmm" (address49 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues49
#axiomsClean matrixFrameOriginal49
#axiomsClean matrixFrameCandidate49
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written49 : RegionPair := ⟨"vbmm","candidate_vbmm",262144⟩


private theorem blockAddress49 (off : Nat) (inside : off < 262144) :
    (DenseTile.matrixIndex 256 1024 off inside).1.val*1024+
      (DenseTile.matrixIndex 256 1024 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 1024 off inside

structure MatrixProgress49 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal49 256 1024 a
  axesB : AxesCandidate49 256 1024 b
  values : ∀ i, i < g*262144 → a.mem "vbmm" i=b.mem "candidate_vbmm" i
  frameA : ∀ (r : RegionName) i, written49.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written49.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal49 prepareCandidate49 workOriginal49 workCandidate49 in
theorem pairedStage49 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_20 : 65536 ≤ limits "vto_copy_20") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vto_copy_20 : 65536 ≤ limits "candidate_vto_copy_20") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm : 262144 ≤ limits "vbmm") (cap_candidate_vbmm : 262144 ≤ limits "candidate_vbmm") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_20" off = t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_5" off = t.mem "candidate_vto_copy_5" off) :
    ∃ a b, StageResult (model rest) limits original49.surfaceBody candidate49.surfaceBody written49 s t a b := by
  let a := prepareOriginal49 rest 256 1024 s
  let b := prepareCandidate49 rest 256 1024 t
  have tracedA : Trace (model rest) limits (startOriginal49 256 1024) s a.val :=
    ⟨a.property,safePrepareOriginal49 rest 256 1024 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate49 256 1024) t b.val :=
    ⟨b.property,safePrepareCandidate49 rest 256 1024 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal49
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate49
    rfl
  have axesA := preparedOriginal49 rest 256 1024 s
  have axesB := preparedCandidate49 rest 256 1024 t
  have progress : MatrixProgress49 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 1)
      (known : MatrixProgress49 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal49 256 1024) (p.setReg "r49_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate49 256 1024) (q.setReg "r49_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress49 s t (g+1) c d := by
    let c := workOriginal49 rest 256 1024 p g known.axesA
    let d := workCandidate49 rest 256 1024 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal49 256 1024) (p.setReg "r49_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal49 rest 256 1024 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_20 cap_vto_copy_5 cap_vbmm⟩
    have nextB : Trace (model rest) limits (bodyCandidate49 256 1024) (q.setReg "r49_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate49 rest 256 1024 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_20 cap_candidate_vto_copy_5 cap_candidate_vbmm⟩
    have related0 (i : Nat) (lives : i < 65536) : p.mem "vto_copy_20" i = q.mem "candidate_vto_copy_20" i := by
      rw [known.frameA "vto_copy_20" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_20" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 524288) : p.mem "vto_copy_5" i = q.mem "candidate_vto_copy_5" i := by
      rw [known.frameA "vto_copy_5" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_5" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal49 rest 256 1024 p g known.axesA,
      stableAxesCandidate49 rest 256 1024 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*262144
      · have outside (i : TileIndex [256,1024]) : off≠address49 g i := by unfold address49; omega
        rw [matrixFrameOriginal49 rest 256 1024 p g known.axesA "vbmm" off (Or.inr outside),
            matrixFrameCandidate49 rest 256 1024 q g known.axesB "candidate_vbmm" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*262144
        have localBound : localOff < 262144 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 256 1024 localOff localBound
        have address : address49 g i=off := by
          unfold address49
          have localEq := blockAddress49 localOff localBound
          change i.1.val*1024+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues49 rest 256 1024 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm" ∨ ∀ i : TileIndex [256,1024], off≠address49 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address49
          change 262144 ≤ off at h
          omega
      exact (matrixFrameOriginal49 rest 256 1024 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm" ∨ ∀ i : TileIndex [256,1024], off≠address49 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address49
          change 262144 ≤ off at h
          omega
      exact (matrixFrameCandidate49 rest 256 1024 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r49_group" 1
    (bodyOriginal49 256 1024) (bodyCandidate49 256 1024) (MatrixProgress49 s t) advance a.val b.val progress
  rw [←widthOriginal49_exact,←widthCandidate49_exact,splitOriginal49,splitCandidate49]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage49
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
