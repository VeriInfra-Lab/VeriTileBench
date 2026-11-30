import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal105 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vadd_9_ptr : RegionName := "vadd_9"
  let vbmm_15_ptr : RegionName := "vbmm_15"
  triton {
    r105_row = tl.arange($(rows))
    r105_col = tl.arange($(cols))
    r105_lane = tl.arange($(1024))
    for r105_group in range($(1)) {
      r105_left = tl.load($(vadd_9_ptr) + ((((((r105_row[:, None] * $(1024)) + r105_lane[None, :]) / $(1024)) % $(256)) * $(1536)) + (((((r105_row[:, None] * $(1024)) + r105_lane[None, :]) / $(128)) % $(8)) * $(192)) + (((r105_row[:, None] * $(1024)) + r105_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r105_right = tl.load($(vto_copy_5_ptr) + ((((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) % $(128)) * $(256)) + ((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r105_value = tl.dot(r105_left, r105_right)
      r105_value = r105_value.to(tl.bfloat16)
      tl.store($(vbmm_15_ptr) + ((r105_group * $(65536)) + (r105_row[:, None] * $(256)) + r105_col[None, :]), r105_value)
    }
  }

theorem widthOriginal105_exact : widthOriginal105 256 256=original105 := rfl

def startOriginal105 (rows cols : Nat) := (widthOriginal105 rows cols).surfaceBody.take 3

def bodyOriginal105 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal105 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal105 (rows cols : Nat) :
    (widthOriginal105 rows cols).surfaceBody = startOriginal105 rows cols ++
      [.forRangeDyn "r105_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyOriginal105 rows cols)] := rfl

structure AxesOriginal105 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r105_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r105_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r105_lane"=some (fun i=>i.1.val)

def prepareOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal105 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal105,widthOriginal105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal105 rows cols (prepareOriginal105 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal105,State.setReg]

theorem safePrepareOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal105 rows cols) s := by
  simp [startOriginal105,widthOriginal105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal105 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal105 rows cols) (s.setReg "r105_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal105,widthOriginal105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal105 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 393216≤b "vadd_9") (source1 : 524288≤b "vto_copy_5") (out : 65536≤b "vbmm_15") :
    Safety.traceSafeList (model rest) b (bodyOriginal105 rows cols) (s.setReg "r105_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal105,widthOriginal105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal105 rows cols s) :
    AxesOriginal105 rows cols (workOriginal105 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal105,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal105

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate105 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  let candidate_vbmm_15_ptr : RegionName := "candidate_vbmm_15"
  triton {
    r105_row = tl.arange($(rows))
    r105_col = tl.arange($(cols))
    r105_lane = tl.arange($(1024))
    for r105_group in range($(1)) {
      r105_left = tl.load($(candidate_vadd_9_ptr) + ((((((r105_row[:, None] * $(1024)) + r105_lane[None, :]) / $(1024)) % $(256)) * $(1536)) + (((((r105_row[:, None] * $(1024)) + r105_lane[None, :]) / $(128)) % $(8)) * $(192)) + (((r105_row[:, None] * $(1024)) + r105_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r105_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) % $(128)) * $(256)) + ((((r105_col[None, :] * $(1024)) + r105_lane[:, None]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r105_value = tl.dot(r105_left, r105_right)
      r105_value = r105_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_15_ptr) + ((r105_group * $(65536)) + (r105_row[:, None] * $(256)) + r105_col[None, :]), r105_value)
    }
  }

theorem widthCandidate105_exact : widthCandidate105 256 256=candidate105 := rfl

def startCandidate105 (rows cols : Nat) := (widthCandidate105 rows cols).surfaceBody.take 3

def bodyCandidate105 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate105 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate105 (rows cols : Nat) :
    (widthCandidate105 rows cols).surfaceBody = startCandidate105 rows cols ++
      [.forRangeDyn "r105_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate105 rows cols)] := rfl

structure AxesCandidate105 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r105_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r105_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r105_lane"=some (fun i=>i.1.val)

def prepareCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate105 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate105,widthCandidate105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate105 rows cols (prepareCandidate105 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate105,State.setReg]

theorem safePrepareCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate105 rows cols) s := by
  simp [startCandidate105,widthCandidate105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate105 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate105 rows cols) (s.setReg "r105_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate105,widthCandidate105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate105 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 393216≤b "candidate_vadd_9") (source1 : 524288≤b "candidate_vto_copy_5") (out : 65536≤b "candidate_vbmm_15") :
    Safety.traceSafeList (model rest) b (bodyCandidate105 rows cols) (s.setReg "r105_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate105,widthCandidate105,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate105 rows cols s) :
    AxesCandidate105 rows cols (workCandidate105 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate105,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate105

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address105 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*65536+i.1.val*256+i.2.1.val

theorem address105_injective {rows cols : Nat} (group : Nat) (fit : cols≤256) :
    Function.Injective (@address105 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address105 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues105 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal105 rows cols s) (b : AxesCandidate105 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤256)
    (same0 : ∀ off, off<393216 → s.mem "vadd_9" off=t.mem "candidate_vadd_9" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_5" off=t.mem "candidate_vto_copy_5" off) (i : TileIndex [rows,cols]) :
    (workOriginal105 rest rows cols s group a).val.mem "vbmm_15" (address105 group i) =
      (workCandidate105 rest rows cols t group b).val.mem "candidate_vbmm_15" (address105 group i) := by
  simp only [workOriginal105,workCandidate105]
  erw [State.scatter_readback "vbmm_15" (address105 group) _ _ i (address105_injective group colsFit),
      State.scatter_readback "candidate_vbmm_15" (address105 group) _ _ i (address105_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal105 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_15" ∨ ∀ i : TileIndex [rows,cols], off≠address105 group i) :
    (workOriginal105 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal105]
  exact State.scatter_frame "vbmm_15" (address105 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate105 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate105 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_15" ∨ ∀ i : TileIndex [rows,cols], off≠address105 group i) :
    (workCandidate105 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate105]
  exact State.scatter_frame "candidate_vbmm_15" (address105 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues105
#axiomsClean matrixFrameOriginal105
#axiomsClean matrixFrameCandidate105
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written105 : RegionPair := ⟨"vbmm_15","candidate_vbmm_15",65536⟩


private theorem blockAddress105 (off : Nat) (inside : off < 65536) :
    (DenseTile.matrixIndex 256 256 off inside).1.val*256+
      (DenseTile.matrixIndex 256 256 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 256 off inside

structure MatrixProgress105 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal105 256 256 a
  axesB : AxesCandidate105 256 256 b
  values : ∀ i, i < g*65536 → a.mem "vbmm_15" i=b.mem "candidate_vbmm_15" i
  frameA : ∀ (r : RegionName) i, written105.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written105.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal105 prepareCandidate105 workOriginal105 workCandidate105 in
theorem pairedStage105 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_9 : 393216 ≤ limits "vadd_9") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vadd_9 : 393216 ≤ limits "candidate_vadd_9") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm_15 : 65536 ≤ limits "vbmm_15") (cap_candidate_vbmm_15 : 65536 ≤ limits "candidate_vbmm_15") (same0 : ∀ off, off < 393216 → s.mem "vadd_9" off = t.mem "candidate_vadd_9" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_5" off = t.mem "candidate_vto_copy_5" off) :
    ∃ a b, StageResult (model rest) limits original105.surfaceBody candidate105.surfaceBody written105 s t a b := by
  let a := prepareOriginal105 rest 256 256 s
  let b := prepareCandidate105 rest 256 256 t
  have tracedA : Trace (model rest) limits (startOriginal105 256 256) s a.val :=
    ⟨a.property,safePrepareOriginal105 rest 256 256 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate105 256 256) t b.val :=
    ⟨b.property,safePrepareCandidate105 rest 256 256 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal105
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate105
    rfl
  have axesA := preparedOriginal105 rest 256 256 s
  have axesB := preparedCandidate105 rest 256 256 t
  have progress : MatrixProgress105 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 1)
      (known : MatrixProgress105 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal105 256 256) (p.setReg "r105_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate105 256 256) (q.setReg "r105_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress105 s t (g+1) c d := by
    let c := workOriginal105 rest 256 256 p g known.axesA
    let d := workCandidate105 rest 256 256 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal105 256 256) (p.setReg "r105_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal105 rest 256 256 p g known.axesA limits (by decide) (by decide) inside cap_vadd_9 cap_vto_copy_5 cap_vbmm_15⟩
    have nextB : Trace (model rest) limits (bodyCandidate105 256 256) (q.setReg "r105_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate105 rest 256 256 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vadd_9 cap_candidate_vto_copy_5 cap_candidate_vbmm_15⟩
    have related0 (i : Nat) (lives : i < 393216) : p.mem "vadd_9" i = q.mem "candidate_vadd_9" i := by
      rw [known.frameA "vadd_9" i (Or.inl (by decide)),known.frameB "candidate_vadd_9" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 524288) : p.mem "vto_copy_5" i = q.mem "candidate_vto_copy_5" i := by
      rw [known.frameA "vto_copy_5" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_5" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal105 rest 256 256 p g known.axesA,
      stableAxesCandidate105 rest 256 256 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*65536
      · have outside (i : TileIndex [256,256]) : off≠address105 g i := by unfold address105; omega
        rw [matrixFrameOriginal105 rest 256 256 p g known.axesA "vbmm_15" off (Or.inr outside),
            matrixFrameCandidate105 rest 256 256 q g known.axesB "candidate_vbmm_15" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*65536
        have localBound : localOff < 65536 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 256 256 localOff localBound
        have address : address105 g i=off := by
          unfold address105
          have localEq := blockAddress105 localOff localBound
          change i.1.val*256+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues105 rest 256 256 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_15" ∨ ∀ i : TileIndex [256,256], off≠address105 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address105
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal105 rest 256 256 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_15" ∨ ∀ i : TileIndex [256,256], off≠address105 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address105
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate105 rest 256 256 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r105_group" 1
    (bodyOriginal105 256 256) (bodyCandidate105 256 256) (MatrixProgress105 s t) advance a.val b.val progress
  rw [←widthOriginal105_exact,←widthCandidate105_exact,splitOriginal105,splitCandidate105]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage105
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
