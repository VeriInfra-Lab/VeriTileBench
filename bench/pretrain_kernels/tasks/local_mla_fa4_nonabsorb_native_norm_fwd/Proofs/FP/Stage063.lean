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

def widthOriginal63 (rows cols : Nat) : ComputeKernel :=
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(128))
    for r63_group in range($(8)) {
      r63_left = tl.load($(vto_copy_22_ptr) + (((((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_right = tl.load($(vbmm_1_ptr) + (((((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r63_group * $(16384)) + (r63_row[:, None] * $(128)) + r63_col[None, :]), r63_value)
    }
  }

theorem widthOriginal63_exact : widthOriginal63 128 128=original63 := rfl

def startOriginal63 (rows cols : Nat) := (widthOriginal63 rows cols).surfaceBody.take 3

def bodyOriginal63 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal63 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal63 (rows cols : Nat) :
    (widthOriginal63 rows cols).surfaceBody = startOriginal63 rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal63 rows cols)] := rfl

structure AxesOriginal63 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r63_lane"=some (fun i=>i.1.val)

def prepareOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal63 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal63,widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal63 rows cols (prepareOriginal63 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal63,State.setReg]

theorem safePrepareOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal63 rows cols) s := by
  simp [startOriginal63,widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal63 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal63 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal63,widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal63 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "vto_copy_22") (source1 : 262144≤b "vbmm_1") (out : 131072≤b "vbmm_3") :
    Safety.traceSafeList (model rest) b (bodyOriginal63 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal63,widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal63 rows cols s) :
    AxesOriginal63 rows cols (workOriginal63 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal63,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal63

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

def widthCandidate63 (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(128))
    for r63_group in range($(8)) {
      r63_left = tl.load($(candidate_vto_copy_22_ptr) + (((((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r63_group % $(8)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r63_group % $(8)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r63_group * $(16384)) + (r63_row[:, None] * $(128)) + r63_col[None, :]), r63_value)
    }
  }

theorem widthCandidate63_exact : widthCandidate63 128 128=candidate63 := rfl

def startCandidate63 (rows cols : Nat) := (widthCandidate63 rows cols).surfaceBody.take 3

def bodyCandidate63 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate63 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate63 (rows cols : Nat) :
    (widthCandidate63 rows cols).surfaceBody = startCandidate63 rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate63 rows cols)] := rfl

structure AxesCandidate63 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r63_lane"=some (fun i=>i.1.val)

def prepareCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate63 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate63 rows cols (prepareCandidate63 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate63,State.setReg]

theorem safePrepareCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate63 rows cols) s := by
  simp [startCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate63 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate63 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate63 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_22") (source1 : 262144≤b "candidate_vbmm_1") (out : 131072≤b "candidate_vbmm_3") :
    Safety.traceSafeList (model rest) b (bodyCandidate63 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate63 rows cols s) :
    AxesCandidate63 rows cols (workCandidate63 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate63,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate63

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

def address63 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address63_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address63 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address63 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues63 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal63 rows cols s) (b : AxesCandidate63 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<131072 → s.mem "vto_copy_22" off=t.mem "candidate_vto_copy_22" off) (same1 : ∀ off, off<262144 → s.mem "vbmm_1" off=t.mem "candidate_vbmm_1" off) (i : TileIndex [rows,cols]) :
    (workOriginal63 rest rows cols s group a).val.mem "vbmm_3" (address63 group i) =
      (workCandidate63 rest rows cols t group b).val.mem "candidate_vbmm_3" (address63 group i) := by
  simp only [workOriginal63,workCandidate63]
  erw [State.scatter_readback "vbmm_3" (address63 group) _ _ i (address63_injective group colsFit),
      State.scatter_readback "candidate_vbmm_3" (address63 group) _ _ i (address63_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal63 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address63 group i) :
    (workOriginal63 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal63]
  exact State.scatter_frame "vbmm_3" (address63 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate63 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address63 group i) :
    (workCandidate63 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate63]
  exact State.scatter_frame "candidate_vbmm_3" (address63 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues63
#axiomsClean matrixFrameOriginal63
#axiomsClean matrixFrameCandidate63
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written63 : RegionPair := ⟨"vbmm_3","candidate_vbmm_3",131072⟩


private theorem blockAddress63 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress63 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal63 128 128 a
  axesB : AxesCandidate63 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_3" i=b.mem "candidate_vbmm_3" i
  frameA : ∀ (r : RegionName) i, written63.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written63.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal63 prepareCandidate63 workOriginal63 workCandidate63 in
theorem pairedStage63 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_22 : 131072 ≤ limits "vto_copy_22") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vto_copy_22 : 131072 ≤ limits "candidate_vto_copy_22") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (cap_vbmm_3 : 131072 ≤ limits "vbmm_3") (cap_candidate_vbmm_3 : 131072 ≤ limits "candidate_vbmm_3") (same0 : ∀ off, off < 131072 → s.mem "vto_copy_22" off = t.mem "candidate_vto_copy_22" off) (same1 : ∀ off, off < 262144 → s.mem "vbmm_1" off = t.mem "candidate_vbmm_1" off) :
    ∃ a b, StageResult (model rest) limits original63.surfaceBody candidate63.surfaceBody written63 s t a b := by
  let a := prepareOriginal63 rest 128 128 s
  let b := prepareCandidate63 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal63 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal63 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate63 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate63 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal63
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate63
    rfl
  have axesA := preparedOriginal63 rest 128 128 s
  have axesB := preparedCandidate63 rest 128 128 t
  have progress : MatrixProgress63 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress63 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal63 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate63 128 128) (q.setReg "r63_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress63 s t (g+1) c d := by
    let c := workOriginal63 rest 128 128 p g known.axesA
    let d := workCandidate63 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal63 128 128) (p.setReg "r63_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal63 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_22 cap_vbmm_1 cap_vbmm_3⟩
    have nextB : Trace (model rest) limits (bodyCandidate63 128 128) (q.setReg "r63_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate63 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_22 cap_candidate_vbmm_1 cap_candidate_vbmm_3⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vto_copy_22" i = q.mem "candidate_vto_copy_22" i := by
      rw [known.frameA "vto_copy_22" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_22" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vbmm_1" i = q.mem "candidate_vbmm_1" i := by
      rw [known.frameA "vbmm_1" i (Or.inl (by decide)),known.frameB "candidate_vbmm_1" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal63 rest 128 128 p g known.axesA,
      stableAxesCandidate63 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address63 g i := by unfold address63; omega
        rw [matrixFrameOriginal63 rest 128 128 p g known.axesA "vbmm_3" off (Or.inr outside),
            matrixFrameCandidate63 rest 128 128 q g known.axesB "candidate_vbmm_3" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address63 g i=off := by
          unfold address63
          have localEq := blockAddress63 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues63 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_3" ∨ ∀ i : TileIndex [128,128], off≠address63 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address63
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal63 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [128,128], off≠address63 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address63
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate63 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r63_group" 8
    (bodyOriginal63 128 128) (bodyCandidate63 128 128) (MatrixProgress63 s t) advance a.val b.val progress
  rw [←widthOriginal63_exact,←widthCandidate63_exact,splitOriginal63,splitCandidate63]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage63
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
