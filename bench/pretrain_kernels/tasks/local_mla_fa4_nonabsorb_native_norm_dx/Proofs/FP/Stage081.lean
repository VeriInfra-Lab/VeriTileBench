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

def widthOriginal81 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vmul_21_ptr : RegionName := "vmul_21"
  let vbmm_9_ptr : RegionName := "vbmm_9"
  triton {
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(128))
    for r81_group in range($(8)) {
      r81_left = tl.load($(vmul_21_ptr) + (((((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) % $(128))), dtype=tl.float32)
      r81_right = tl.load($(vto_copy_24_ptr) + (((((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) % $(128)) * $(192)) + (((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r81_value = tl.dot(r81_left, r81_right)
      r81_value = r81_value.to(tl.float32)
      tl.store($(vbmm_9_ptr) + ((r81_group * $(24576)) + (r81_row[:, None] * $(192)) + r81_col[None, :]), r81_value)
    }
  }

theorem widthOriginal81_exact : widthOriginal81 128 192=original81 := rfl

def startOriginal81 (rows cols : Nat) := (widthOriginal81 rows cols).surfaceBody.take 3

def bodyOriginal81 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal81 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal81 (rows cols : Nat) :
    (widthOriginal81 rows cols).surfaceBody = startOriginal81 rows cols ++
      [.forRangeDyn "r81_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal81 rows cols)] := rfl

structure AxesOriginal81 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r81_lane"=some (fun i=>i.1.val)

def prepareOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal81 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal81,widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal81 rows cols (prepareOriginal81 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal81,State.setReg]

theorem safePrepareOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal81 rows cols) s := by
  simp [startOriginal81,widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal81 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal81 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal81,widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal81 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "vmul_21") (source1 : 196608≤b "vto_copy_24") (out : 196608≤b "vbmm_9") :
    Safety.traceSafeList (model rest) b (bodyOriginal81 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal81,widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal81 rows cols s) :
    AxesOriginal81 rows cols (workOriginal81 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal81,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal81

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

def widthCandidate81 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  let candidate_vbmm_9_ptr : RegionName := "candidate_vbmm_9"
  triton {
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(128))
    for r81_group in range($(8)) {
      r81_left = tl.load($(candidate_vmul_21_ptr) + (((((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r81_group % $(8)) * $(16384)) + (r81_row[:, None] * $(128)) + r81_lane[None, :]) % $(128))), dtype=tl.float32)
      r81_right = tl.load($(candidate_vto_copy_24_ptr) + (((((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) % $(128)) * $(192)) + (((((r81_group % $(8)) * $(24576)) + (r81_col[None, :] * $(128)) + r81_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r81_value = tl.dot(r81_left, r81_right)
      r81_value = r81_value.to(tl.float32)
      tl.store($(candidate_vbmm_9_ptr) + ((r81_group * $(24576)) + (r81_row[:, None] * $(192)) + r81_col[None, :]), r81_value)
    }
  }

theorem widthCandidate81_exact : widthCandidate81 128 192=candidate81 := rfl

def startCandidate81 (rows cols : Nat) := (widthCandidate81 rows cols).surfaceBody.take 3

def bodyCandidate81 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate81 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate81 (rows cols : Nat) :
    (widthCandidate81 rows cols).surfaceBody = startCandidate81 rows cols ++
      [.forRangeDyn "r81_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate81 rows cols)] := rfl

structure AxesCandidate81 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r81_lane"=some (fun i=>i.1.val)

def prepareCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate81 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate81,widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate81 rows cols (prepareCandidate81 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate81,State.setReg]

theorem safePrepareCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate81 rows cols) s := by
  simp [startCandidate81,widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate81 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate81 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate81,widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate81 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vmul_21") (source1 : 196608≤b "candidate_vto_copy_24") (out : 196608≤b "candidate_vbmm_9") :
    Safety.traceSafeList (model rest) b (bodyCandidate81 rows cols) (s.setReg "r81_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate81,widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate81 rows cols s) :
    AxesCandidate81 rows cols (workCandidate81 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate81,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate81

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

def address81 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*192+i.2.1.val

theorem address81_injective {rows cols : Nat} (group : Nat) (fit : cols≤192) :
    Function.Injective (@address81 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address81 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues81 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal81 rows cols s) (b : AxesCandidate81 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤192)
    (same0 : ∀ off, off<131072 → s.mem "vmul_21" off=t.mem "candidate_vmul_21" off) (same1 : ∀ off, off<196608 → s.mem "vto_copy_24" off=t.mem "candidate_vto_copy_24" off) (i : TileIndex [rows,cols]) :
    (workOriginal81 rest rows cols s group a).val.mem "vbmm_9" (address81 group i) =
      (workCandidate81 rest rows cols t group b).val.mem "candidate_vbmm_9" (address81 group i) := by
  simp only [workOriginal81,workCandidate81]
  erw [State.scatter_readback "vbmm_9" (address81 group) _ _ i (address81_injective group colsFit),
      State.scatter_readback "candidate_vbmm_9" (address81 group) _ _ i (address81_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal81 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_9" ∨ ∀ i : TileIndex [rows,cols], off≠address81 group i) :
    (workOriginal81 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal81]
  exact State.scatter_frame "vbmm_9" (address81 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate81 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate81 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_9" ∨ ∀ i : TileIndex [rows,cols], off≠address81 group i) :
    (workCandidate81 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate81]
  exact State.scatter_frame "candidate_vbmm_9" (address81 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues81
#axiomsClean matrixFrameOriginal81
#axiomsClean matrixFrameCandidate81
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written81 : RegionPair := ⟨"vbmm_9","candidate_vbmm_9",196608⟩


private theorem blockAddress81 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 128 192 off inside).1.val*192+
      (DenseTile.matrixIndex 128 192 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 192 off inside

structure MatrixProgress81 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal81 128 192 a
  axesB : AxesCandidate81 128 192 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_9" i=b.mem "candidate_vbmm_9" i
  frameA : ∀ (r : RegionName) i, written81.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written81.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal81 prepareCandidate81 workOriginal81 workCandidate81 in
theorem pairedStage81 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_21 : 131072 ≤ limits "vmul_21") (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_candidate_vmul_21 : 131072 ≤ limits "candidate_vmul_21") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (cap_vbmm_9 : 196608 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 196608 ≤ limits "candidate_vbmm_9") (same0 : ∀ off, off < 131072 → s.mem "vmul_21" off = t.mem "candidate_vmul_21" off) (same1 : ∀ off, off < 196608 → s.mem "vto_copy_24" off = t.mem "candidate_vto_copy_24" off) :
    ∃ a b, StageResult (model rest) limits original81.surfaceBody candidate81.surfaceBody written81 s t a b := by
  let a := prepareOriginal81 rest 128 192 s
  let b := prepareCandidate81 rest 128 192 t
  have tracedA : Trace (model rest) limits (startOriginal81 128 192) s a.val :=
    ⟨a.property,safePrepareOriginal81 rest 128 192 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate81 128 192) t b.val :=
    ⟨b.property,safePrepareCandidate81 rest 128 192 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal81
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate81
    rfl
  have axesA := preparedOriginal81 rest 128 192 s
  have axesB := preparedCandidate81 rest 128 192 t
  have progress : MatrixProgress81 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress81 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal81 128 192) (p.setReg "r81_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate81 128 192) (q.setReg "r81_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress81 s t (g+1) c d := by
    let c := workOriginal81 rest 128 192 p g known.axesA
    let d := workCandidate81 rest 128 192 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal81 128 192) (p.setReg "r81_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal81 rest 128 192 p g known.axesA limits (by decide) (by decide) inside cap_vmul_21 cap_vto_copy_24 cap_vbmm_9⟩
    have nextB : Trace (model rest) limits (bodyCandidate81 128 192) (q.setReg "r81_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate81 rest 128 192 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vmul_21 cap_candidate_vto_copy_24 cap_candidate_vbmm_9⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vmul_21" i = q.mem "candidate_vmul_21" i := by
      rw [known.frameA "vmul_21" i (Or.inl (by decide)),known.frameB "candidate_vmul_21" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_24" i = q.mem "candidate_vto_copy_24" i := by
      rw [known.frameA "vto_copy_24" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_24" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal81 rest 128 192 p g known.axesA,
      stableAxesCandidate81 rest 128 192 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [128,192]) : off≠address81 g i := by unfold address81; omega
        rw [matrixFrameOriginal81 rest 128 192 p g known.axesA "vbmm_9" off (Or.inr outside),
            matrixFrameCandidate81 rest 128 192 q g known.axesB "candidate_vbmm_9" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 192 localOff localBound
        have address : address81 g i=off := by
          unfold address81
          have localEq := blockAddress81 localOff localBound
          change i.1.val*192+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues81 rest 128 192 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_9" ∨ ∀ i : TileIndex [128,192], off≠address81 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address81
          change 196608 ≤ off at h
          omega
      exact (matrixFrameOriginal81 rest 128 192 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_9" ∨ ∀ i : TileIndex [128,192], off≠address81 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address81
          change 196608 ≤ off at h
          omega
      exact (matrixFrameCandidate81 rest 128 192 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r81_group" 8
    (bodyOriginal81 128 192) (bodyCandidate81 128 192) (MatrixProgress81 s t) advance a.val b.val progress
  rw [←widthOriginal81_exact,←widthCandidate81_exact,splitOriginal81,splitCandidate81]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage81
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
