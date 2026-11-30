import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal66 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vbmm_4_ptr : RegionName := "vbmm_4"
  triton {
    r66_row = tl.arange($(rows))
    r66_col = tl.arange($(cols))
    r66_lane = tl.arange($(192))
    for r66_group in range($(8)) {
      r66_left = tl.load($(vto_copy_23_ptr) + (((((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) % $(192))), dtype=tl.float32)
      r66_right = tl.load($(vto_copy_24_ptr) + (((((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) % $(128)) * $(192)) + (((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r66_value = tl.dot(r66_left, r66_right)
      r66_value = r66_value.to(tl.float32)
      tl.store($(vbmm_4_ptr) + ((r66_group * $(16384)) + (r66_row[:, None] * $(128)) + r66_col[None, :]), r66_value)
    }
  }

theorem widthOriginal66_exact : widthOriginal66 128 128=original66 := rfl

def startOriginal66 (rows cols : Nat) := (widthOriginal66 rows cols).surfaceBody.take 3

def bodyOriginal66 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal66 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal66 (rows cols : Nat) :
    (widthOriginal66 rows cols).surfaceBody = startOriginal66 rows cols ++
      [.forRangeDyn "r66_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal66 rows cols)] := rfl

structure AxesOriginal66 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r66_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r66_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r66_lane"=some (fun i=>i.1.val)

def prepareOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal66 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal66,widthOriginal66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal66 rows cols (prepareOriginal66 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal66,State.setReg]

theorem safePrepareOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal66 rows cols) s := by
  simp [startOriginal66,widthOriginal66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal66 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal66 rows cols) (s.setReg "r66_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal66,widthOriginal66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal66 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_23") (source1 : 196608≤b "vto_copy_24") (out : 131072≤b "vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyOriginal66 rows cols) (s.setReg "r66_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal66,widthOriginal66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal66 rows cols s) :
    AxesOriginal66 rows cols (workOriginal66 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal66,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal66

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate66 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r66_row = tl.arange($(rows))
    r66_col = tl.arange($(cols))
    r66_lane = tl.arange($(192))
    for r66_group in range($(8)) {
      r66_left = tl.load($(candidate_vto_copy_23_ptr) + (((((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r66_group % $(8)) * $(24576)) + (r66_row[:, None] * $(192)) + r66_lane[None, :]) % $(192))), dtype=tl.float32)
      r66_right = tl.load($(candidate_vto_copy_24_ptr) + (((((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) % $(128)) * $(192)) + (((((r66_group % $(8)) * $(24576)) + (r66_lane[:, None] * $(128)) + r66_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r66_value = tl.dot(r66_left, r66_right)
      r66_value = r66_value.to(tl.float32)
      tl.store($(candidate_vbmm_4_ptr) + ((r66_group * $(16384)) + (r66_row[:, None] * $(128)) + r66_col[None, :]), r66_value)
    }
  }

theorem widthCandidate66_exact : widthCandidate66 128 128=candidate66 := rfl

def startCandidate66 (rows cols : Nat) := (widthCandidate66 rows cols).surfaceBody.take 3

def bodyCandidate66 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate66 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate66 (rows cols : Nat) :
    (widthCandidate66 rows cols).surfaceBody = startCandidate66 rows cols ++
      [.forRangeDyn "r66_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate66 rows cols)] := rfl

structure AxesCandidate66 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r66_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r66_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r66_lane"=some (fun i=>i.1.val)

def prepareCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate66 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate66 rows cols (prepareCandidate66 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate66,State.setReg]

theorem safePrepareCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate66 rows cols) s := by
  simp [startCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate66 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate66 rows cols) (s.setReg "r66_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate66 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_23") (source1 : 196608≤b "candidate_vto_copy_24") (out : 131072≤b "candidate_vbmm_4") :
    Safety.traceSafeList (model rest) b (bodyCandidate66 rows cols) (s.setReg "r66_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate66 rows cols s) :
    AxesCandidate66 rows cols (workCandidate66 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate66,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate66

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address66 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address66_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address66 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address66 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues66 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal66 rows cols s) (b : AxesCandidate66 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_23" off=t.mem "candidate_vto_copy_23" off) (same1 : ∀ off, off<196608 → s.mem "vto_copy_24" off=t.mem "candidate_vto_copy_24" off) (i : TileIndex [rows,cols]) :
    (workOriginal66 rest rows cols s group a).val.mem "vbmm_4" (address66 group i) =
      (workCandidate66 rest rows cols t group b).val.mem "candidate_vbmm_4" (address66 group i) := by
  simp only [workOriginal66,workCandidate66]
  erw [State.scatter_readback "vbmm_4" (address66 group) _ _ i (address66_injective group colsFit),
      State.scatter_readback "candidate_vbmm_4" (address66 group) _ _ i (address66_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal66 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address66 group i) :
    (workOriginal66 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal66]
  exact State.scatter_frame "vbmm_4" (address66 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate66 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate66 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address66 group i) :
    (workCandidate66 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate66]
  exact State.scatter_frame "candidate_vbmm_4" (address66 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues66
#axiomsClean matrixFrameOriginal66
#axiomsClean matrixFrameCandidate66
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written66 : RegionPair := ⟨"vbmm_4","candidate_vbmm_4",131072⟩


private theorem blockAddress66 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress66 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal66 128 128 a
  axesB : AxesCandidate66 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_4" i=b.mem "candidate_vbmm_4" i
  frameA : ∀ (r : RegionName) i, written66.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written66.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal66 prepareCandidate66 workOriginal66 workCandidate66 in
theorem pairedStage66 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_23 : 196608 ≤ limits "vto_copy_23") (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_candidate_vto_copy_23 : 196608 ≤ limits "candidate_vto_copy_23") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (cap_vbmm_4 : 131072 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 131072 ≤ limits "candidate_vbmm_4") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_23" off = t.mem "candidate_vto_copy_23" off) (same1 : ∀ off, off < 196608 → s.mem "vto_copy_24" off = t.mem "candidate_vto_copy_24" off) :
    ∃ a b, StageResult (model rest) limits original66.surfaceBody candidate66.surfaceBody written66 s t a b := by
  let a := prepareOriginal66 rest 128 128 s
  let b := prepareCandidate66 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal66 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal66 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate66 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate66 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal66
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate66
    rfl
  have axesA := preparedOriginal66 rest 128 128 s
  have axesB := preparedCandidate66 rest 128 128 t
  have progress : MatrixProgress66 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress66 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal66 128 128) (p.setReg "r66_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate66 128 128) (q.setReg "r66_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress66 s t (g+1) c d := by
    let c := workOriginal66 rest 128 128 p g known.axesA
    let d := workCandidate66 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal66 128 128) (p.setReg "r66_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal66 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_23 cap_vto_copy_24 cap_vbmm_4⟩
    have nextB : Trace (model rest) limits (bodyCandidate66 128 128) (q.setReg "r66_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate66 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_23 cap_candidate_vto_copy_24 cap_candidate_vbmm_4⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_23" i = q.mem "candidate_vto_copy_23" i := by
      rw [known.frameA "vto_copy_23" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_23" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_24" i = q.mem "candidate_vto_copy_24" i := by
      rw [known.frameA "vto_copy_24" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_24" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal66 rest 128 128 p g known.axesA,
      stableAxesCandidate66 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address66 g i := by unfold address66; omega
        rw [matrixFrameOriginal66 rest 128 128 p g known.axesA "vbmm_4" off (Or.inr outside),
            matrixFrameCandidate66 rest 128 128 q g known.axesB "candidate_vbmm_4" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address66 g i=off := by
          unfold address66
          have localEq := blockAddress66 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues66 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address66 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address66
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal66 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠address66 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address66
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate66 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r66_group" 8
    (bodyOriginal66 128 128) (bodyCandidate66 128 128) (MatrixProgress66 s t) advance a.val b.val progress
  rw [←widthOriginal66_exact,←widthCandidate66_exact,splitOriginal66,splitCandidate66]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage66
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
