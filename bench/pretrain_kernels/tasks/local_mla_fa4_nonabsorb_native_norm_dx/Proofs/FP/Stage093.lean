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

def widthOriginal93 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  let vmul_22_ptr : RegionName := "vmul_22"
  let vbmm_12_ptr : RegionName := "vbmm_12"
  triton {
    r93_row = tl.arange($(rows))
    r93_col = tl.arange($(cols))
    r93_lane = tl.arange($(128))
    for r93_group in range($(8)) {
      r93_left = tl.load($(vto_copy_20_ptr) + (((((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) % $(192))), dtype=tl.float32)
      r93_right = tl.load($(vmul_22_ptr) + (((((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) % $(128))), dtype=tl.float32)
      r93_value = tl.dot(r93_left, r93_right)
      r93_value = r93_value.to(tl.float32)
      tl.store($(vbmm_12_ptr) + ((r93_group * $(24576)) + (r93_row[:, None] * $(128)) + r93_col[None, :]), r93_value)
    }
  }

theorem widthOriginal93_exact : widthOriginal93 192 128=original93 := rfl

def startOriginal93 (rows cols : Nat) := (widthOriginal93 rows cols).surfaceBody.take 3

def bodyOriginal93 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal93 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal93 (rows cols : Nat) :
    (widthOriginal93 rows cols).surfaceBody = startOriginal93 rows cols ++
      [.forRangeDyn "r93_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal93 rows cols)] := rfl

structure AxesOriginal93 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r93_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r93_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r93_lane"=some (fun i=>i.1.val)

def prepareOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal93 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal93,widthOriginal93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal93 rows cols (prepareOriginal93 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal93,State.setReg]

theorem safePrepareOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal93 rows cols) s := by
  simp [startOriginal93,widthOriginal93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal93 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal93 rows cols) (s.setReg "r93_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal93,widthOriginal93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal93 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_20") (source1 : 131072≤b "vmul_22") (out : 196608≤b "vbmm_12") :
    Safety.traceSafeList (model rest) b (bodyOriginal93 rows cols) (s.setReg "r93_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal93,widthOriginal93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal93 rows cols s) :
    AxesOriginal93 rows cols (workOriginal93 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal93,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal93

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

def widthCandidate93 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vbmm_12_ptr : RegionName := "candidate_vbmm_12"
  triton {
    r93_row = tl.arange($(rows))
    r93_col = tl.arange($(cols))
    r93_lane = tl.arange($(128))
    for r93_group in range($(8)) {
      r93_left = tl.load($(candidate_vto_copy_20_ptr) + (((((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r93_group % $(8)) * $(24576)) + (r93_lane[None, :] * $(192)) + r93_row[:, None]) % $(192))), dtype=tl.float32)
      r93_right = tl.load($(candidate_vmul_22_ptr) + (((((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r93_group % $(8)) * $(16384)) + (r93_lane[:, None] * $(128)) + r93_col[None, :]) % $(128))), dtype=tl.float32)
      r93_value = tl.dot(r93_left, r93_right)
      r93_value = r93_value.to(tl.float32)
      tl.store($(candidate_vbmm_12_ptr) + ((r93_group * $(24576)) + (r93_row[:, None] * $(128)) + r93_col[None, :]), r93_value)
    }
  }

theorem widthCandidate93_exact : widthCandidate93 192 128=candidate93 := rfl

def startCandidate93 (rows cols : Nat) := (widthCandidate93 rows cols).surfaceBody.take 3

def bodyCandidate93 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate93 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate93 (rows cols : Nat) :
    (widthCandidate93 rows cols).surfaceBody = startCandidate93 rows cols ++
      [.forRangeDyn "r93_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate93 rows cols)] := rfl

structure AxesCandidate93 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r93_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r93_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r93_lane"=some (fun i=>i.1.val)

def prepareCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate93 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate93,widthCandidate93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate93 rows cols (prepareCandidate93 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate93,State.setReg]

theorem safePrepareCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate93 rows cols) s := by
  simp [startCandidate93,widthCandidate93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate93 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate93 rows cols) (s.setReg "r93_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate93,widthCandidate93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate93 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_20") (source1 : 131072≤b "candidate_vmul_22") (out : 196608≤b "candidate_vbmm_12") :
    Safety.traceSafeList (model rest) b (bodyCandidate93 rows cols) (s.setReg "r93_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate93,widthCandidate93,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate93 rows cols s) :
    AxesCandidate93 rows cols (workCandidate93 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate93,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate93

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

def address93 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*128+i.2.1.val

theorem address93_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address93 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address93 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues93 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal93 rows cols s) (b : AxesCandidate93 rows cols t)
    (rowsFit : rows≤192) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_20" off=t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off<131072 → s.mem "vmul_22" off=t.mem "candidate_vmul_22" off) (i : TileIndex [rows,cols]) :
    (workOriginal93 rest rows cols s group a).val.mem "vbmm_12" (address93 group i) =
      (workCandidate93 rest rows cols t group b).val.mem "candidate_vbmm_12" (address93 group i) := by
  simp only [workOriginal93,workCandidate93]
  erw [State.scatter_readback "vbmm_12" (address93 group) _ _ i (address93_injective group colsFit),
      State.scatter_readback "candidate_vbmm_12" (address93 group) _ _ i (address93_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal93 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_12" ∨ ∀ i : TileIndex [rows,cols], off≠address93 group i) :
    (workOriginal93 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal93]
  exact State.scatter_frame "vbmm_12" (address93 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate93 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate93 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_12" ∨ ∀ i : TileIndex [rows,cols], off≠address93 group i) :
    (workCandidate93 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate93]
  exact State.scatter_frame "candidate_vbmm_12" (address93 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues93
#axiomsClean matrixFrameOriginal93
#axiomsClean matrixFrameCandidate93
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written93 : RegionPair := ⟨"vbmm_12","candidate_vbmm_12",196608⟩


private theorem blockAddress93 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 192 128 off inside).1.val*128+
      (DenseTile.matrixIndex 192 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 192 128 off inside

structure MatrixProgress93 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal93 192 128 a
  axesB : AxesCandidate93 192 128 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_12" i=b.mem "candidate_vbmm_12" i
  frameA : ∀ (r : RegionName) i, written93.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written93.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal93 prepareCandidate93 workOriginal93 workCandidate93 in
theorem pairedStage93 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_20 : 196608 ≤ limits "vto_copy_20") (cap_vmul_22 : 131072 ≤ limits "vmul_22") (cap_candidate_vto_copy_20 : 196608 ≤ limits "candidate_vto_copy_20") (cap_candidate_vmul_22 : 131072 ≤ limits "candidate_vmul_22") (cap_vbmm_12 : 196608 ≤ limits "vbmm_12") (cap_candidate_vbmm_12 : 196608 ≤ limits "candidate_vbmm_12") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_20" off = t.mem "candidate_vto_copy_20" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_22" off = t.mem "candidate_vmul_22" off) :
    ∃ a b, StageResult (model rest) limits original93.surfaceBody candidate93.surfaceBody written93 s t a b := by
  let a := prepareOriginal93 rest 192 128 s
  let b := prepareCandidate93 rest 192 128 t
  have tracedA : Trace (model rest) limits (startOriginal93 192 128) s a.val :=
    ⟨a.property,safePrepareOriginal93 rest 192 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate93 192 128) t b.val :=
    ⟨b.property,safePrepareCandidate93 rest 192 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal93
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate93
    rfl
  have axesA := preparedOriginal93 rest 192 128 s
  have axesB := preparedCandidate93 rest 192 128 t
  have progress : MatrixProgress93 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress93 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal93 192 128) (p.setReg "r93_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate93 192 128) (q.setReg "r93_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress93 s t (g+1) c d := by
    let c := workOriginal93 rest 192 128 p g known.axesA
    let d := workCandidate93 rest 192 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal93 192 128) (p.setReg "r93_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal93 rest 192 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_20 cap_vmul_22 cap_vbmm_12⟩
    have nextB : Trace (model rest) limits (bodyCandidate93 192 128) (q.setReg "r93_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate93 rest 192 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_20 cap_candidate_vmul_22 cap_candidate_vbmm_12⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_20" i = q.mem "candidate_vto_copy_20" i := by
      rw [known.frameA "vto_copy_20" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_20" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 131072) : p.mem "vmul_22" i = q.mem "candidate_vmul_22" i := by
      rw [known.frameA "vmul_22" i (Or.inl (by decide)),known.frameB "candidate_vmul_22" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal93 rest 192 128 p g known.axesA,
      stableAxesCandidate93 rest 192 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [192,128]) : off≠address93 g i := by unfold address93; omega
        rw [matrixFrameOriginal93 rest 192 128 p g known.axesA "vbmm_12" off (Or.inr outside),
            matrixFrameCandidate93 rest 192 128 q g known.axesB "candidate_vbmm_12" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 192 128 localOff localBound
        have address : address93 g i=off := by
          unfold address93
          have localEq := blockAddress93 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues93 rest 192 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_12" ∨ ∀ i : TileIndex [192,128], off≠address93 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address93
          change 196608 ≤ off at h
          omega
      exact (matrixFrameOriginal93 rest 192 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_12" ∨ ∀ i : TileIndex [192,128], off≠address93 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address93
          change 196608 ≤ off at h
          omega
      exact (matrixFrameCandidate93 rest 192 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r93_group" 8
    (bodyOriginal93 192 128) (bodyCandidate93 192 128) (MatrixProgress93 s t) advance a.val b.val progress
  rw [←widthOriginal93_exact,←widthCandidate93_exact,splitOriginal93,splitCandidate93]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage93
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
