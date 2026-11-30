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

def widthOriginal55 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r55_row = tl.arange($(rows))
    r55_col = tl.arange($(cols))
    r55_lane = tl.arange($(192))
    for r55_group in range($(8)) {
      r55_left = tl.load($(vto_copy_21_ptr) + (((((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) % $(192))), dtype=tl.float32)
      r55_right = tl.load($(vto_copy_22_ptr) + (((((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) % $(128)) * $(192)) + (((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r55_value = tl.dot(r55_left, r55_right)
      r55_value = r55_value.to(tl.float32)
      tl.store($(vbmm_2_ptr) + ((r55_group * $(16384)) + (r55_row[:, None] * $(128)) + r55_col[None, :]), r55_value)
    }
  }

theorem widthOriginal55_exact : widthOriginal55 128 128=original55 := rfl

def startOriginal55 (rows cols : Nat) := (widthOriginal55 rows cols).surfaceBody.take 3

def bodyOriginal55 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal55 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal55 (rows cols : Nat) :
    (widthOriginal55 rows cols).surfaceBody = startOriginal55 rows cols ++
      [.forRangeDyn "r55_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal55 rows cols)] := rfl

structure AxesOriginal55 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r55_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r55_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r55_lane"=some (fun i=>i.1.val)

def prepareOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal55 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal55,widthOriginal55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal55 rows cols (prepareOriginal55 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal55,State.setReg]

theorem safePrepareOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal55 rows cols) s := by
  simp [startOriginal55,widthOriginal55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal55 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal55 rows cols) (s.setReg "r55_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal55,widthOriginal55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal55 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_21") (source1 : 196608≤b "vto_copy_22") (out : 131072≤b "vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyOriginal55 rows cols) (s.setReg "r55_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal55,widthOriginal55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal55 rows cols s) :
    AxesOriginal55 rows cols (workOriginal55 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal55,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal55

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

def widthCandidate55 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r55_row = tl.arange($(rows))
    r55_col = tl.arange($(cols))
    r55_lane = tl.arange($(192))
    for r55_group in range($(8)) {
      r55_left = tl.load($(candidate_vto_copy_21_ptr) + (((((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) / $(24576)) % $(8)) * $(24576)) + ((((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r55_group % $(8)) * $(24576)) + (r55_row[:, None] * $(192)) + r55_lane[None, :]) % $(192))), dtype=tl.float32)
      r55_right = tl.load($(candidate_vto_copy_22_ptr) + (((((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) / $(24576)) % $(8)) * $(24576)) + (((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) % $(128)) * $(192)) + (((((r55_group % $(8)) * $(24576)) + (r55_lane[:, None] * $(128)) + r55_col[None, :]) / $(128)) % $(192))), dtype=tl.float32)
      r55_value = tl.dot(r55_left, r55_right)
      r55_value = r55_value.to(tl.float32)
      tl.store($(candidate_vbmm_2_ptr) + ((r55_group * $(16384)) + (r55_row[:, None] * $(128)) + r55_col[None, :]), r55_value)
    }
  }

theorem widthCandidate55_exact : widthCandidate55 128 128=candidate55 := rfl

def startCandidate55 (rows cols : Nat) := (widthCandidate55 rows cols).surfaceBody.take 3

def bodyCandidate55 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate55 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate55 (rows cols : Nat) :
    (widthCandidate55 rows cols).surfaceBody = startCandidate55 rows cols ++
      [.forRangeDyn "r55_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate55 rows cols)] := rfl

structure AxesCandidate55 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r55_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r55_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r55_lane"=some (fun i=>i.1.val)

def prepareCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate55 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate55 rows cols (prepareCandidate55 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate55,State.setReg]

theorem safePrepareCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate55 rows cols) s := by
  simp [startCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate55 rows cols) (s.setReg "r55_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate55 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_21") (source1 : 196608≤b "candidate_vto_copy_22") (out : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyCandidate55 rows cols) (s.setReg "r55_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate55,widthCandidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate55 rows cols s) :
    AxesCandidate55 rows cols (workCandidate55 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate55,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate55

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

def address55 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address55_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address55 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address55 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues55 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal55 rows cols s) (b : AxesCandidate55 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_21" off=t.mem "candidate_vto_copy_21" off) (same1 : ∀ off, off<196608 → s.mem "vto_copy_22" off=t.mem "candidate_vto_copy_22" off) (i : TileIndex [rows,cols]) :
    (workOriginal55 rest rows cols s group a).val.mem "vbmm_2" (address55 group i) =
      (workCandidate55 rest rows cols t group b).val.mem "candidate_vbmm_2" (address55 group i) := by
  simp only [workOriginal55,workCandidate55]
  erw [State.scatter_readback "vbmm_2" (address55 group) _ _ i (address55_injective group colsFit),
      State.scatter_readback "candidate_vbmm_2" (address55 group) _ _ i (address55_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal55 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address55 group i) :
    (workOriginal55 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal55]
  exact State.scatter_frame "vbmm_2" (address55 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate55 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate55 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address55 group i) :
    (workCandidate55 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate55]
  exact State.scatter_frame "candidate_vbmm_2" (address55 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues55
#axiomsClean matrixFrameOriginal55
#axiomsClean matrixFrameCandidate55
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written55 : RegionPair := ⟨"vbmm_2","candidate_vbmm_2",131072⟩


private theorem blockAddress55 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress55 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal55 128 128 a
  axesB : AxesCandidate55 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_2" i=b.mem "candidate_vbmm_2" i
  frameA : ∀ (r : RegionName) i, written55.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written55.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal55 prepareCandidate55 workOriginal55 workCandidate55 in
theorem pairedStage55 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_21 : 196608 ≤ limits "vto_copy_21") (cap_vto_copy_22 : 196608 ≤ limits "vto_copy_22") (cap_candidate_vto_copy_21 : 196608 ≤ limits "candidate_vto_copy_21") (cap_candidate_vto_copy_22 : 196608 ≤ limits "candidate_vto_copy_22") (cap_vbmm_2 : 131072 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 131072 ≤ limits "candidate_vbmm_2") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_21" off = t.mem "candidate_vto_copy_21" off) (same1 : ∀ off, off < 196608 → s.mem "vto_copy_22" off = t.mem "candidate_vto_copy_22" off) :
    ∃ a b, StageResult (model rest) limits original55.surfaceBody candidate55.surfaceBody written55 s t a b := by
  let a := prepareOriginal55 rest 128 128 s
  let b := prepareCandidate55 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal55 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal55 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate55 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate55 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal55
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate55
    rfl
  have axesA := preparedOriginal55 rest 128 128 s
  have axesB := preparedCandidate55 rest 128 128 t
  have progress : MatrixProgress55 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress55 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal55 128 128) (p.setReg "r55_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate55 128 128) (q.setReg "r55_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress55 s t (g+1) c d := by
    let c := workOriginal55 rest 128 128 p g known.axesA
    let d := workCandidate55 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal55 128 128) (p.setReg "r55_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal55 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_21 cap_vto_copy_22 cap_vbmm_2⟩
    have nextB : Trace (model rest) limits (bodyCandidate55 128 128) (q.setReg "r55_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate55 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_21 cap_candidate_vto_copy_22 cap_candidate_vbmm_2⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_21" i = q.mem "candidate_vto_copy_21" i := by
      rw [known.frameA "vto_copy_21" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_21" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_22" i = q.mem "candidate_vto_copy_22" i := by
      rw [known.frameA "vto_copy_22" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_22" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal55 rest 128 128 p g known.axesA,
      stableAxesCandidate55 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address55 g i := by unfold address55; omega
        rw [matrixFrameOriginal55 rest 128 128 p g known.axesA "vbmm_2" off (Or.inr outside),
            matrixFrameCandidate55 rest 128 128 q g known.axesB "candidate_vbmm_2" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address55 g i=off := by
          unfold address55
          have localEq := blockAddress55 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues55 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address55 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address55
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal55 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address55 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address55
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate55 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r55_group" 8
    (bodyOriginal55 128 128) (bodyCandidate55 128 128) (MatrixProgress55 s t) advance a.val b.val progress
  rw [←widthOriginal55_exact,←widthCandidate55_exact,splitOriginal55,splitCandidate55]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage55
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
