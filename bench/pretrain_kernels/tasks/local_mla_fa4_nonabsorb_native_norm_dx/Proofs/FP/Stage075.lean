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

def widthOriginal75 (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_7_ptr : RegionName := "vbmm_7"
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(128))
    for r75_group in range($(8)) {
      r75_left = tl.load($(vmm_4_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r75_right = tl.load($(vbmm_1_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r75_value = tl.dot(r75_left, r75_right)
      r75_value = r75_value.to(tl.bfloat16)
      tl.store($(vbmm_7_ptr) + ((r75_group * $(16384)) + (r75_row[:, None] * $(128)) + r75_col[None, :]), r75_value)
    }
  }

theorem widthOriginal75_exact : widthOriginal75 128 128=original75 := rfl

def startOriginal75 (rows cols : Nat) := (widthOriginal75 rows cols).surfaceBody.take 3

def bodyOriginal75 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal75 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal75 (rows cols : Nat) :
    (widthOriginal75 rows cols).surfaceBody = startOriginal75 rows cols ++
      [.forRangeDyn "r75_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal75 rows cols)] := rfl

structure AxesOriginal75 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r75_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r75_lane"=some (fun i=>i.1.val)

def prepareOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal75 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal75,widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal75 rows cols (prepareOriginal75 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal75,State.setReg]

theorem safePrepareOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal75 rows cols) s := by
  simp [startOriginal75,widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal75 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal75 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal75,widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal75 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "vmm_4") (source1 : 262144≤b "vbmm_1") (out : 131072≤b "vbmm_7") :
    Safety.traceSafeList (model rest) b (bodyOriginal75 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal75,widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal75 rows cols s) :
    AxesOriginal75 rows cols (workOriginal75 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal75,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal75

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

def widthCandidate75 (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(128))
    for r75_group in range($(8)) {
      r75_left = tl.load($(candidate_vmm_4_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r75_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r75_value = tl.dot(r75_left, r75_right)
      r75_value = r75_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_7_ptr) + ((r75_group * $(16384)) + (r75_row[:, None] * $(128)) + r75_col[None, :]), r75_value)
    }
  }

theorem widthCandidate75_exact : widthCandidate75 128 128=candidate75 := rfl

def startCandidate75 (rows cols : Nat) := (widthCandidate75 rows cols).surfaceBody.take 3

def bodyCandidate75 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate75 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate75 (rows cols : Nat) :
    (widthCandidate75 rows cols).surfaceBody = startCandidate75 rows cols ++
      [.forRangeDyn "r75_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate75 rows cols)] := rfl

structure AxesCandidate75 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r75_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r75_lane"=some (fun i=>i.1.val)

def prepareCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate75 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate75,widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate75 rows cols (prepareCandidate75 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate75,State.setReg]

theorem safePrepareCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate75 rows cols) s := by
  simp [startCandidate75,widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate75 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate75 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate75,widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate75 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "candidate_vmm_4") (source1 : 262144≤b "candidate_vbmm_1") (out : 131072≤b "candidate_vbmm_7") :
    Safety.traceSafeList (model rest) b (bodyCandidate75 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate75,widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate75 rows cols s) :
    AxesCandidate75 rows cols (workCandidate75 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate75,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate75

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

def address75 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address75_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address75 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address75 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues75 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal75 rows cols s) (b : AxesCandidate75 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<262144 → s.mem "vmm_4" off=t.mem "candidate_vmm_4" off) (same1 : ∀ off, off<262144 → s.mem "vbmm_1" off=t.mem "candidate_vbmm_1" off) (i : TileIndex [rows,cols]) :
    (workOriginal75 rest rows cols s group a).val.mem "vbmm_7" (address75 group i) =
      (workCandidate75 rest rows cols t group b).val.mem "candidate_vbmm_7" (address75 group i) := by
  simp only [workOriginal75,workCandidate75]
  erw [State.scatter_readback "vbmm_7" (address75 group) _ _ i (address75_injective group colsFit),
      State.scatter_readback "candidate_vbmm_7" (address75 group) _ _ i (address75_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal75 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_7" ∨ ∀ i : TileIndex [rows,cols], off≠address75 group i) :
    (workOriginal75 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal75]
  exact State.scatter_frame "vbmm_7" (address75 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate75 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate75 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_7" ∨ ∀ i : TileIndex [rows,cols], off≠address75 group i) :
    (workCandidate75 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate75]
  exact State.scatter_frame "candidate_vbmm_7" (address75 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues75
#axiomsClean matrixFrameOriginal75
#axiomsClean matrixFrameCandidate75
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written75 : RegionPair := ⟨"vbmm_7","candidate_vbmm_7",131072⟩


private theorem blockAddress75 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress75 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal75 128 128 a
  axesB : AxesCandidate75 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_7" i=b.mem "candidate_vbmm_7" i
  frameA : ∀ (r : RegionName) i, written75.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written75.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal75 prepareCandidate75 workOriginal75 workCandidate75 in
theorem pairedStage75 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (cap_vbmm_7 : 131072 ≤ limits "vbmm_7") (cap_candidate_vbmm_7 : 131072 ≤ limits "candidate_vbmm_7") (same0 : ∀ off, off < 262144 → s.mem "vmm_4" off = t.mem "candidate_vmm_4" off) (same1 : ∀ off, off < 262144 → s.mem "vbmm_1" off = t.mem "candidate_vbmm_1" off) :
    ∃ a b, StageResult (model rest) limits original75.surfaceBody candidate75.surfaceBody written75 s t a b := by
  let a := prepareOriginal75 rest 128 128 s
  let b := prepareCandidate75 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal75 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal75 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate75 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate75 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal75
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate75
    rfl
  have axesA := preparedOriginal75 rest 128 128 s
  have axesB := preparedCandidate75 rest 128 128 t
  have progress : MatrixProgress75 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress75 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal75 128 128) (p.setReg "r75_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate75 128 128) (q.setReg "r75_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress75 s t (g+1) c d := by
    let c := workOriginal75 rest 128 128 p g known.axesA
    let d := workCandidate75 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal75 128 128) (p.setReg "r75_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal75 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vmm_4 cap_vbmm_1 cap_vbmm_7⟩
    have nextB : Trace (model rest) limits (bodyCandidate75 128 128) (q.setReg "r75_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate75 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vmm_4 cap_candidate_vbmm_1 cap_candidate_vbmm_7⟩
    have related0 (i : Nat) (lives : i < 262144) : p.mem "vmm_4" i = q.mem "candidate_vmm_4" i := by
      rw [known.frameA "vmm_4" i (Or.inl (by decide)),known.frameB "candidate_vmm_4" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vbmm_1" i = q.mem "candidate_vbmm_1" i := by
      rw [known.frameA "vbmm_1" i (Or.inl (by decide)),known.frameB "candidate_vbmm_1" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal75 rest 128 128 p g known.axesA,
      stableAxesCandidate75 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address75 g i := by unfold address75; omega
        rw [matrixFrameOriginal75 rest 128 128 p g known.axesA "vbmm_7" off (Or.inr outside),
            matrixFrameCandidate75 rest 128 128 q g known.axesB "candidate_vbmm_7" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address75 g i=off := by
          unfold address75
          have localEq := blockAddress75 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues75 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_7" ∨ ∀ i : TileIndex [128,128], off≠address75 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address75
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal75 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_7" ∨ ∀ i : TileIndex [128,128], off≠address75 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address75
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate75 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r75_group" 8
    (bodyOriginal75 128 128) (bodyCandidate75 128 128) (MatrixProgress75 s t) advance a.val b.val progress
  rw [←widthOriginal75_exact,←widthCandidate75_exact,splitOriginal75,splitCandidate75]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage75
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
