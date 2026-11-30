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

def widthOriginal96 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vadd_8_ptr : RegionName := "vadd_8"
  let vbmm_12_ptr : RegionName := "vbmm_12"
  triton {
    r96_row = tl.arange($(rows))
    r96_col = tl.arange($(cols))
    r96_lane = tl.arange($(1024))
    for r96_group in range($(1)) {
      r96_left = tl.load($(vadd_8_ptr) + ((((((r96_row[:, None] * $(1024)) + r96_lane[None, :]) / $(1024)) % $(256)) * $(1024)) + (((((r96_row[:, None] * $(1024)) + r96_lane[None, :]) / $(128)) % $(8)) * $(128)) + (((r96_row[:, None] * $(1024)) + r96_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r96_right = tl.load($(vto_copy_5_ptr) + ((((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) % $(128)) * $(256)) + ((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r96_value = tl.dot(r96_left, r96_right)
      r96_value = r96_value.to(tl.bfloat16)
      tl.store($(vbmm_12_ptr) + ((r96_group * $(65536)) + (r96_row[:, None] * $(256)) + r96_col[None, :]), r96_value)
    }
  }

theorem widthOriginal96_exact : widthOriginal96 256 256=original96 := rfl

def startOriginal96 (rows cols : Nat) := (widthOriginal96 rows cols).surfaceBody.take 3

def bodyOriginal96 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal96 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal96 (rows cols : Nat) :
    (widthOriginal96 rows cols).surfaceBody = startOriginal96 rows cols ++
      [.forRangeDyn "r96_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyOriginal96 rows cols)] := rfl

structure AxesOriginal96 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r96_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r96_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r96_lane"=some (fun i=>i.1.val)

def prepareOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal96 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal96,widthOriginal96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal96 rows cols (prepareOriginal96 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal96,State.setReg]

theorem safePrepareOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal96 rows cols) s := by
  simp [startOriginal96,widthOriginal96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal96 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal96 rows cols) (s.setReg "r96_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal96,widthOriginal96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal96 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 262144≤b "vadd_8") (source1 : 524288≤b "vto_copy_5") (out : 65536≤b "vbmm_12") :
    Safety.traceSafeList (model rest) b (bodyOriginal96 rows cols) (s.setReg "r96_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal96,widthOriginal96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal96 rows cols s) :
    AxesOriginal96 rows cols (workOriginal96 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal96,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal96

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

def widthCandidate96 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vbmm_12_ptr : RegionName := "candidate_vbmm_12"
  triton {
    r96_row = tl.arange($(rows))
    r96_col = tl.arange($(cols))
    r96_lane = tl.arange($(1024))
    for r96_group in range($(1)) {
      r96_left = tl.load($(candidate_vadd_8_ptr) + ((((((r96_row[:, None] * $(1024)) + r96_lane[None, :]) / $(1024)) % $(256)) * $(1024)) + (((((r96_row[:, None] * $(1024)) + r96_lane[None, :]) / $(128)) % $(8)) * $(128)) + (((r96_row[:, None] * $(1024)) + r96_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r96_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) % $(128)) * $(256)) + ((((r96_col[None, :] * $(1024)) + r96_lane[:, None]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r96_value = tl.dot(r96_left, r96_right)
      r96_value = r96_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_12_ptr) + ((r96_group * $(65536)) + (r96_row[:, None] * $(256)) + r96_col[None, :]), r96_value)
    }
  }

theorem widthCandidate96_exact : widthCandidate96 256 256=candidate96 := rfl

def startCandidate96 (rows cols : Nat) := (widthCandidate96 rows cols).surfaceBody.take 3

def bodyCandidate96 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate96 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate96 (rows cols : Nat) :
    (widthCandidate96 rows cols).surfaceBody = startCandidate96 rows cols ++
      [.forRangeDyn "r96_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate96 rows cols)] := rfl

structure AxesCandidate96 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r96_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r96_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r96_lane"=some (fun i=>i.1.val)

def prepareCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate96 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate96,widthCandidate96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate96 rows cols (prepareCandidate96 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate96,State.setReg]

theorem safePrepareCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate96 rows cols) s := by
  simp [startCandidate96,widthCandidate96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate96 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate96 rows cols) (s.setReg "r96_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate96,widthCandidate96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate96 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 262144≤b "candidate_vadd_8") (source1 : 524288≤b "candidate_vto_copy_5") (out : 65536≤b "candidate_vbmm_12") :
    Safety.traceSafeList (model rest) b (bodyCandidate96 rows cols) (s.setReg "r96_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate96,widthCandidate96,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate96 rows cols s) :
    AxesCandidate96 rows cols (workCandidate96 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate96,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate96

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

def address96 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*65536+i.1.val*256+i.2.1.val

theorem address96_injective {rows cols : Nat} (group : Nat) (fit : cols≤256) :
    Function.Injective (@address96 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address96 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues96 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal96 rows cols s) (b : AxesCandidate96 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤256)
    (same0 : ∀ off, off<262144 → s.mem "vadd_8" off=t.mem "candidate_vadd_8" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_5" off=t.mem "candidate_vto_copy_5" off) (i : TileIndex [rows,cols]) :
    (workOriginal96 rest rows cols s group a).val.mem "vbmm_12" (address96 group i) =
      (workCandidate96 rest rows cols t group b).val.mem "candidate_vbmm_12" (address96 group i) := by
  simp only [workOriginal96,workCandidate96]
  erw [State.scatter_readback "vbmm_12" (address96 group) _ _ i (address96_injective group colsFit),
      State.scatter_readback "candidate_vbmm_12" (address96 group) _ _ i (address96_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal96 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_12" ∨ ∀ i : TileIndex [rows,cols], off≠address96 group i) :
    (workOriginal96 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal96]
  exact State.scatter_frame "vbmm_12" (address96 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate96 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate96 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_12" ∨ ∀ i : TileIndex [rows,cols], off≠address96 group i) :
    (workCandidate96 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate96]
  exact State.scatter_frame "candidate_vbmm_12" (address96 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues96
#axiomsClean matrixFrameOriginal96
#axiomsClean matrixFrameCandidate96
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written96 : RegionPair := ⟨"vbmm_12","candidate_vbmm_12",65536⟩


private theorem blockAddress96 (off : Nat) (inside : off < 65536) :
    (DenseTile.matrixIndex 256 256 off inside).1.val*256+
      (DenseTile.matrixIndex 256 256 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 256 off inside

structure MatrixProgress96 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal96 256 256 a
  axesB : AxesCandidate96 256 256 b
  values : ∀ i, i < g*65536 → a.mem "vbmm_12" i=b.mem "candidate_vbmm_12" i
  frameA : ∀ (r : RegionName) i, written96.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written96.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal96 prepareCandidate96 workOriginal96 workCandidate96 in
theorem pairedStage96 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_8 : 262144 ≤ limits "vadd_8") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vadd_8 : 262144 ≤ limits "candidate_vadd_8") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm_12 : 65536 ≤ limits "vbmm_12") (cap_candidate_vbmm_12 : 65536 ≤ limits "candidate_vbmm_12") (same0 : ∀ off, off < 262144 → s.mem "vadd_8" off = t.mem "candidate_vadd_8" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_5" off = t.mem "candidate_vto_copy_5" off) :
    ∃ a b, StageResult (model rest) limits original96.surfaceBody candidate96.surfaceBody written96 s t a b := by
  let a := prepareOriginal96 rest 256 256 s
  let b := prepareCandidate96 rest 256 256 t
  have tracedA : Trace (model rest) limits (startOriginal96 256 256) s a.val :=
    ⟨a.property,safePrepareOriginal96 rest 256 256 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate96 256 256) t b.val :=
    ⟨b.property,safePrepareCandidate96 rest 256 256 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal96
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate96
    rfl
  have axesA := preparedOriginal96 rest 256 256 s
  have axesB := preparedCandidate96 rest 256 256 t
  have progress : MatrixProgress96 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 1)
      (known : MatrixProgress96 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal96 256 256) (p.setReg "r96_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate96 256 256) (q.setReg "r96_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress96 s t (g+1) c d := by
    let c := workOriginal96 rest 256 256 p g known.axesA
    let d := workCandidate96 rest 256 256 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal96 256 256) (p.setReg "r96_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal96 rest 256 256 p g known.axesA limits (by decide) (by decide) inside cap_vadd_8 cap_vto_copy_5 cap_vbmm_12⟩
    have nextB : Trace (model rest) limits (bodyCandidate96 256 256) (q.setReg "r96_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate96 rest 256 256 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vadd_8 cap_candidate_vto_copy_5 cap_candidate_vbmm_12⟩
    have related0 (i : Nat) (lives : i < 262144) : p.mem "vadd_8" i = q.mem "candidate_vadd_8" i := by
      rw [known.frameA "vadd_8" i (Or.inl (by decide)),known.frameB "candidate_vadd_8" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 524288) : p.mem "vto_copy_5" i = q.mem "candidate_vto_copy_5" i := by
      rw [known.frameA "vto_copy_5" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_5" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal96 rest 256 256 p g known.axesA,
      stableAxesCandidate96 rest 256 256 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*65536
      · have outside (i : TileIndex [256,256]) : off≠address96 g i := by unfold address96; omega
        rw [matrixFrameOriginal96 rest 256 256 p g known.axesA "vbmm_12" off (Or.inr outside),
            matrixFrameCandidate96 rest 256 256 q g known.axesB "candidate_vbmm_12" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*65536
        have localBound : localOff < 65536 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 256 256 localOff localBound
        have address : address96 g i=off := by
          unfold address96
          have localEq := blockAddress96 localOff localBound
          change i.1.val*256+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues96 rest 256 256 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_12" ∨ ∀ i : TileIndex [256,256], off≠address96 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address96
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal96 rest 256 256 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_12" ∨ ∀ i : TileIndex [256,256], off≠address96 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address96
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate96 rest 256 256 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r96_group" 1
    (bodyOriginal96 256 256) (bodyCandidate96 256 256) (MatrixProgress96 s t) advance a.val b.val progress
  rw [←widthOriginal96_exact,←widthCandidate96_exact,splitOriginal96,splitCandidate96]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage96
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
