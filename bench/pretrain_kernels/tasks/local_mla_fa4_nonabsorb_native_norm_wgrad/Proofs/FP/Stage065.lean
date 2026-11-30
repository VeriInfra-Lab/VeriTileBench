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

def widthOriginal65 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  let vbmm_4_ptr : RegionName := "vbmm_4"
  triton {
    r65_row = tl.arange($(rows))
    r65_col = tl.arange($(cols))
    r65_lane = tl.arange($(192))
    for r65_group in range($(8)) {
      r65_left = tl.load($(vto_copy_24_ptr) + (((((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) % $(192))), dtype=tl.float32)
      r65_right = tl.load($(vto_copy_25_ptr) + (((((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) % $(128)) * $(192)) + (((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r65_value = tl.dot(r65_left, r65_right)
      r65_value = r65_value.to(tl.float32)
      tl.store($(vbmm_4_ptr) + ((r65_group * $(16384)) + (r65_row[:, None] * $(128)) + r65_col[None, :]), r65_value)
    }
  }

theorem widthOriginal65_exact : widthOriginal65 128 128=original65 := rfl

def startOriginal65 (rows cols : Nat) := (widthOriginal65 rows cols).surfaceBody.take 3

def bodyOriginal65 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal65 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal65 (rows cols : Nat) :
    (widthOriginal65 rows cols).surfaceBody = startOriginal65 rows cols ++
      [.forRangeDyn "r65_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal65 rows cols)] := rfl

structure AxesOriginal65 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r65_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r65_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r65_lane"=some (fun i=>i.1.val)

def prepareOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal65 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal65,widthOriginal65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal65 rows cols (prepareOriginal65 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal65,State.setReg]

theorem safePrepareOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal65 rows cols) s := by
  simp [startOriginal65,widthOriginal65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal65 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal65 rows cols) (s.setReg "r65_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal65,widthOriginal65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal65 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_24") (source1 : 196608≤b "vto_copy_25") (out : 131072≤b "vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyOriginal65 rows cols) (s.setReg "r65_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal65,widthOriginal65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal65 rows cols s) :
    AxesOriginal65 rows cols (workOriginal65 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal65,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal65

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

def widthCandidate65 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r65_row = tl.arange($(rows))
    r65_col = tl.arange($(cols))
    r65_lane = tl.arange($(192))
    for r65_group in range($(8)) {
      r65_left = tl.load($(candidate_vto_copy_24_ptr) + (((((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r65_group % $(8)) * $(24576)) + (r65_row[:, None] * $(192)) + r65_lane[None, :]) % $(192))), dtype=tl.float32)
      r65_right = tl.load($(candidate_vto_copy_25_ptr) + (((((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) % $(128)) * $(192)) + (((((r65_group % $(8)) * $(24576)) + (r65_lane[:, None] * $(128)) + r65_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r65_value = tl.dot(r65_left, r65_right)
      r65_value = r65_value.to(tl.float32)
      tl.store($(candidate_vbmm_4_ptr) + ((r65_group * $(16384)) + (r65_row[:, None] * $(128)) + r65_col[None, :]), r65_value)
    }
  }

theorem widthCandidate65_exact : widthCandidate65 128 128=candidate65 := rfl

def startCandidate65 (rows cols : Nat) := (widthCandidate65 rows cols).surfaceBody.take 3

def bodyCandidate65 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate65 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate65 (rows cols : Nat) :
    (widthCandidate65 rows cols).surfaceBody = startCandidate65 rows cols ++
      [.forRangeDyn "r65_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate65 rows cols)] := rfl

structure AxesCandidate65 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r65_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r65_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r65_lane"=some (fun i=>i.1.val)

def prepareCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate65 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate65,widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate65 rows cols (prepareCandidate65 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate65,State.setReg]

theorem safePrepareCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate65 rows cols) s := by
  simp [startCandidate65,widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate65 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate65 rows cols) (s.setReg "r65_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate65,widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate65 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_24") (source1 : 196608≤b "candidate_vto_copy_25") (out : 131072≤b "candidate_vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyCandidate65 rows cols) (s.setReg "r65_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate65,widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate65 rows cols s) :
    AxesCandidate65 rows cols (workCandidate65 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate65,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate65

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

def address65 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address65_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address65 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address65 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues65 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal65 rows cols s) (b : AxesCandidate65 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_24" off=t.mem "candidate_vto_copy_24" off) (same1 : ∀ off, off<196608 → s.mem "vto_copy_25" off=t.mem "candidate_vto_copy_25" off) (i : TileIndex [rows,cols]) :
    (workOriginal65 rest rows cols s group a).val.mem "vbmm_4" (address65 group i) =
      (workCandidate65 rest rows cols t group b).val.mem "candidate_vbmm_4" (address65 group i) := by
  simp only [workOriginal65,workCandidate65]
  erw [State.scatter_readback "vbmm_4" (address65 group) _ _ i (address65_injective group colsFit),
      State.scatter_readback "candidate_vbmm_4" (address65 group) _ _ i (address65_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal65 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address65 group i) :
    (workOriginal65 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal65]
  exact State.scatter_frame "vbmm_4" (address65 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate65 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate65 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address65 group i) :
    (workCandidate65 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate65]
  exact State.scatter_frame "candidate_vbmm_4" (address65 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues65
#axiomsClean matrixFrameOriginal65
#axiomsClean matrixFrameCandidate65
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written65 : RegionPair := ⟨"vbmm_4","candidate_vbmm_4",131072⟩


private theorem blockAddress65 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress65 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal65 128 128 a
  axesB : AxesCandidate65 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_4" i=b.mem "candidate_vbmm_4" i
  frameA : ∀ (r : RegionName) i, written65.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written65.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal65 prepareCandidate65 workOriginal65 workCandidate65 in
theorem pairedStage65 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_vto_copy_25 : 196608 ≤ limits "vto_copy_25") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (cap_candidate_vto_copy_25 : 196608 ≤ limits "candidate_vto_copy_25") (cap_vbmm_4 : 131072 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 131072 ≤ limits "candidate_vbmm_4") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_24" off = t.mem "candidate_vto_copy_24" off) (same1 : ∀ off, off < 196608 → s.mem "vto_copy_25" off = t.mem "candidate_vto_copy_25" off) :
    ∃ a b, StageResult (model rest) limits original65.surfaceBody candidate65.surfaceBody written65 s t a b := by
  let a := prepareOriginal65 rest 128 128 s
  let b := prepareCandidate65 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal65 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal65 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate65 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate65 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal65
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate65
    rfl
  have axesA := preparedOriginal65 rest 128 128 s
  have axesB := preparedCandidate65 rest 128 128 t
  have progress : MatrixProgress65 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress65 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal65 128 128) (p.setReg "r65_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate65 128 128) (q.setReg "r65_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress65 s t (g+1) c d := by
    let c := workOriginal65 rest 128 128 p g known.axesA
    let d := workCandidate65 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal65 128 128) (p.setReg "r65_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal65 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_24 cap_vto_copy_25 cap_vbmm_4⟩
    have nextB : Trace (model rest) limits (bodyCandidate65 128 128) (q.setReg "r65_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate65 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_24 cap_candidate_vto_copy_25 cap_candidate_vbmm_4⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_24" i = q.mem "candidate_vto_copy_24" i := by
      rw [known.frameA "vto_copy_24" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_24" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_25" i = q.mem "candidate_vto_copy_25" i := by
      rw [known.frameA "vto_copy_25" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_25" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal65 rest 128 128 p g known.axesA,
      stableAxesCandidate65 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address65 g i := by unfold address65; omega
        rw [matrixFrameOriginal65 rest 128 128 p g known.axesA "vbmm_4" off (Or.inr outside),
            matrixFrameCandidate65 rest 128 128 q g known.axesB "candidate_vbmm_4" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address65 g i=off := by
          unfold address65
          have localEq := blockAddress65 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues65 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address65 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address65
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal65 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address65 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address65
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate65 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r65_group" 8
    (bodyOriginal65 128 128) (bodyCandidate65 128 128) (MatrixProgress65 s t) advance a.val b.val progress
  rw [←widthOriginal65_exact,←widthCandidate65_exact,splitOriginal65,splitCandidate65]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage65
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
