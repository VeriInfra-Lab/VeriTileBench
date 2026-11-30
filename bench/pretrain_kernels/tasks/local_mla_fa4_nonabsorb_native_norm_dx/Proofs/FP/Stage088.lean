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

def widthOriginal88 (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_11_ptr : RegionName := "vbmm_11"
  triton {
    r88_row = tl.arange($(rows))
    r88_col = tl.arange($(cols))
    r88_lane = tl.arange($(128))
    for r88_group in range($(8)) {
      r88_left = tl.load($(vmm_4_ptr) + (((((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r88_right = tl.load($(vbmm_1_ptr) + (((((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r88_value = tl.dot(r88_left, r88_right)
      r88_value = r88_value.to(tl.bfloat16)
      tl.store($(vbmm_11_ptr) + ((r88_group * $(16384)) + (r88_row[:, None] * $(128)) + r88_col[None, :]), r88_value)
    }
  }

theorem widthOriginal88_exact : widthOriginal88 128 128=original88 := rfl

def startOriginal88 (rows cols : Nat) := (widthOriginal88 rows cols).surfaceBody.take 3

def bodyOriginal88 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal88 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal88 (rows cols : Nat) :
    (widthOriginal88 rows cols).surfaceBody = startOriginal88 rows cols ++
      [.forRangeDyn "r88_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal88 rows cols)] := rfl

structure AxesOriginal88 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r88_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r88_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r88_lane"=some (fun i=>i.1.val)

def prepareOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal88 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal88,widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal88 rows cols (prepareOriginal88 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal88,State.setReg]

theorem safePrepareOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal88 rows cols) s := by
  simp [startOriginal88,widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal88 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal88 rows cols) (s.setReg "r88_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal88,widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal88 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "vmm_4") (source1 : 262144≤b "vbmm_1") (out : 131072≤b "vbmm_11") :
    Safety.traceSafeList (model rest) b (bodyOriginal88 rows cols) (s.setReg "r88_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal88,widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal88 rows cols s) :
    AxesOriginal88 rows cols (workOriginal88 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal88,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal88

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

def widthCandidate88 (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_11_ptr : RegionName := "candidate_vbmm_11"
  triton {
    r88_row = tl.arange($(rows))
    r88_col = tl.arange($(cols))
    r88_lane = tl.arange($(128))
    for r88_group in range($(8)) {
      r88_left = tl.load($(candidate_vmm_4_ptr) + (((((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r88_group % $(8)) * $(16384)) + (r88_row[:, None] * $(128)) + r88_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r88_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r88_group % $(8)) * $(16384)) + (r88_col[None, :] * $(128)) + r88_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r88_value = tl.dot(r88_left, r88_right)
      r88_value = r88_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_11_ptr) + ((r88_group * $(16384)) + (r88_row[:, None] * $(128)) + r88_col[None, :]), r88_value)
    }
  }

theorem widthCandidate88_exact : widthCandidate88 128 128=candidate88 := rfl

def startCandidate88 (rows cols : Nat) := (widthCandidate88 rows cols).surfaceBody.take 3

def bodyCandidate88 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate88 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate88 (rows cols : Nat) :
    (widthCandidate88 rows cols).surfaceBody = startCandidate88 rows cols ++
      [.forRangeDyn "r88_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate88 rows cols)] := rfl

structure AxesCandidate88 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r88_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r88_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r88_lane"=some (fun i=>i.1.val)

def prepareCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate88 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate88,widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate88 rows cols (prepareCandidate88 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate88,State.setReg]

theorem safePrepareCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate88 rows cols) s := by
  simp [startCandidate88,widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate88 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate88 rows cols) (s.setReg "r88_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate88,widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate88 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "candidate_vmm_4") (source1 : 262144≤b "candidate_vbmm_1") (out : 131072≤b "candidate_vbmm_11") :
    Safety.traceSafeList (model rest) b (bodyCandidate88 rows cols) (s.setReg "r88_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate88,widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate88 rows cols s) :
    AxesCandidate88 rows cols (workCandidate88 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate88,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate88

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

def address88 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address88_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address88 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address88 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues88 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal88 rows cols s) (b : AxesCandidate88 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<262144 → s.mem "vmm_4" off=t.mem "candidate_vmm_4" off) (same1 : ∀ off, off<262144 → s.mem "vbmm_1" off=t.mem "candidate_vbmm_1" off) (i : TileIndex [rows,cols]) :
    (workOriginal88 rest rows cols s group a).val.mem "vbmm_11" (address88 group i) =
      (workCandidate88 rest rows cols t group b).val.mem "candidate_vbmm_11" (address88 group i) := by
  simp only [workOriginal88,workCandidate88]
  erw [State.scatter_readback "vbmm_11" (address88 group) _ _ i (address88_injective group colsFit),
      State.scatter_readback "candidate_vbmm_11" (address88 group) _ _ i (address88_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal88 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_11" ∨ ∀ i : TileIndex [rows,cols], off≠address88 group i) :
    (workOriginal88 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal88]
  exact State.scatter_frame "vbmm_11" (address88 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate88 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate88 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_11" ∨ ∀ i : TileIndex [rows,cols], off≠address88 group i) :
    (workCandidate88 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate88]
  exact State.scatter_frame "candidate_vbmm_11" (address88 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues88
#axiomsClean matrixFrameOriginal88
#axiomsClean matrixFrameCandidate88
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written88 : RegionPair := ⟨"vbmm_11","candidate_vbmm_11",131072⟩


private theorem blockAddress88 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress88 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal88 128 128 a
  axesB : AxesCandidate88 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_11" i=b.mem "candidate_vbmm_11" i
  frameA : ∀ (r : RegionName) i, written88.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written88.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal88 prepareCandidate88 workOriginal88 workCandidate88 in
theorem pairedStage88 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (cap_vbmm_11 : 131072 ≤ limits "vbmm_11") (cap_candidate_vbmm_11 : 131072 ≤ limits "candidate_vbmm_11") (same0 : ∀ off, off < 262144 → s.mem "vmm_4" off = t.mem "candidate_vmm_4" off) (same1 : ∀ off, off < 262144 → s.mem "vbmm_1" off = t.mem "candidate_vbmm_1" off) :
    ∃ a b, StageResult (model rest) limits original88.surfaceBody candidate88.surfaceBody written88 s t a b := by
  let a := prepareOriginal88 rest 128 128 s
  let b := prepareCandidate88 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal88 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal88 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate88 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate88 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal88
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate88
    rfl
  have axesA := preparedOriginal88 rest 128 128 s
  have axesB := preparedCandidate88 rest 128 128 t
  have progress : MatrixProgress88 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress88 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal88 128 128) (p.setReg "r88_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate88 128 128) (q.setReg "r88_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress88 s t (g+1) c d := by
    let c := workOriginal88 rest 128 128 p g known.axesA
    let d := workCandidate88 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal88 128 128) (p.setReg "r88_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal88 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vmm_4 cap_vbmm_1 cap_vbmm_11⟩
    have nextB : Trace (model rest) limits (bodyCandidate88 128 128) (q.setReg "r88_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate88 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vmm_4 cap_candidate_vbmm_1 cap_candidate_vbmm_11⟩
    have related0 (i : Nat) (lives : i < 262144) : p.mem "vmm_4" i = q.mem "candidate_vmm_4" i := by
      rw [known.frameA "vmm_4" i (Or.inl (by decide)),known.frameB "candidate_vmm_4" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vbmm_1" i = q.mem "candidate_vbmm_1" i := by
      rw [known.frameA "vbmm_1" i (Or.inl (by decide)),known.frameB "candidate_vbmm_1" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal88 rest 128 128 p g known.axesA,
      stableAxesCandidate88 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address88 g i := by unfold address88; omega
        rw [matrixFrameOriginal88 rest 128 128 p g known.axesA "vbmm_11" off (Or.inr outside),
            matrixFrameCandidate88 rest 128 128 q g known.axesB "candidate_vbmm_11" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address88 g i=off := by
          unfold address88
          have localEq := blockAddress88 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues88 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_11" ∨ ∀ i : TileIndex [128,128], off≠address88 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address88
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal88 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_11" ∨ ∀ i : TileIndex [128,128], off≠address88 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address88
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate88 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r88_group" 8
    (bodyOriginal88 128 128) (bodyCandidate88 128 128) (MatrixProgress88 s t) advance a.val b.val progress
  rw [←widthOriginal88_exact,←widthCandidate88_exact,splitOriginal88,splitCandidate88]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage88
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
