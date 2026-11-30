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

def widthOriginal90 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  let vmul_22_ptr : RegionName := "vmul_22"
  let vbmm_11_ptr : RegionName := "vbmm_11"
  triton {
    r90_row = tl.arange($(rows))
    r90_col = tl.arange($(cols))
    r90_lane = tl.arange($(128))
    for r90_group in range($(8)) {
      r90_left = tl.load($(vto_copy_21_ptr) + (((((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) % $(192))), dtype=tl.float32)
      r90_right = tl.load($(vmul_22_ptr) + (((((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) % $(128))), dtype=tl.float32)
      r90_value = tl.dot(r90_left, r90_right)
      r90_value = r90_value.to(tl.float32)
      tl.store($(vbmm_11_ptr) + ((r90_group * $(24576)) + (r90_row[:, None] * $(128)) + r90_col[None, :]), r90_value)
    }
  }

theorem widthOriginal90_exact : widthOriginal90 192 128=original90 := rfl

def startOriginal90 (rows cols : Nat) := (widthOriginal90 rows cols).surfaceBody.take 3

def bodyOriginal90 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal90 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal90 (rows cols : Nat) :
    (widthOriginal90 rows cols).surfaceBody = startOriginal90 rows cols ++
      [.forRangeDyn "r90_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal90 rows cols)] := rfl

structure AxesOriginal90 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r90_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r90_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r90_lane"=some (fun i=>i.1.val)

def prepareOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal90 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal90,widthOriginal90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal90 rows cols (prepareOriginal90 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal90,State.setReg]

theorem safePrepareOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal90 rows cols) s := by
  simp [startOriginal90,widthOriginal90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal90 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal90 rows cols) (s.setReg "r90_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal90,widthOriginal90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal90 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_21") (source1 : 131072≤b "vmul_22") (out : 196608≤b "vbmm_11") :
    Safety.traceSafeList (model rest) b (bodyOriginal90 rows cols) (s.setReg "r90_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal90,widthOriginal90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal90 rows cols s) :
    AxesOriginal90 rows cols (workOriginal90 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal90,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal90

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

def widthCandidate90 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vbmm_11_ptr : RegionName := "candidate_vbmm_11"
  triton {
    r90_row = tl.arange($(rows))
    r90_col = tl.arange($(cols))
    r90_lane = tl.arange($(128))
    for r90_group in range($(8)) {
      r90_left = tl.load($(candidate_vto_copy_21_ptr) + (((((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r90_group % $(8)) * $(24576)) + (r90_lane[None, :] * $(192)) + r90_row[:, None]) % $(192))), dtype=tl.float32)
      r90_right = tl.load($(candidate_vmul_22_ptr) + (((((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(128)) + r90_col[None, :]) % $(128))), dtype=tl.float32)
      r90_value = tl.dot(r90_left, r90_right)
      r90_value = r90_value.to(tl.float32)
      tl.store($(candidate_vbmm_11_ptr) + ((r90_group * $(24576)) + (r90_row[:, None] * $(128)) + r90_col[None, :]), r90_value)
    }
  }

theorem widthCandidate90_exact : widthCandidate90 192 128=candidate90 := rfl

def startCandidate90 (rows cols : Nat) := (widthCandidate90 rows cols).surfaceBody.take 3

def bodyCandidate90 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate90 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate90 (rows cols : Nat) :
    (widthCandidate90 rows cols).surfaceBody = startCandidate90 rows cols ++
      [.forRangeDyn "r90_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate90 rows cols)] := rfl

structure AxesCandidate90 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r90_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r90_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r90_lane"=some (fun i=>i.1.val)

def prepareCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate90 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate90,widthCandidate90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate90 rows cols (prepareCandidate90 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate90,State.setReg]

theorem safePrepareCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate90 rows cols) s := by
  simp [startCandidate90,widthCandidate90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate90 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate90 rows cols) (s.setReg "r90_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate90,widthCandidate90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate90 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_21") (source1 : 131072≤b "candidate_vmul_22") (out : 196608≤b "candidate_vbmm_11") :
    Safety.traceSafeList (model rest) b (bodyCandidate90 rows cols) (s.setReg "r90_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate90,widthCandidate90,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate90 rows cols s) :
    AxesCandidate90 rows cols (workCandidate90 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate90,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate90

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

def address90 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*128+i.2.1.val

theorem address90_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address90 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address90 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues90 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal90 rows cols s) (b : AxesCandidate90 rows cols t)
    (rowsFit : rows≤192) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_21" off=t.mem "candidate_vto_copy_21" off) (same1 : ∀ off, off<131072 → s.mem "vmul_22" off=t.mem "candidate_vmul_22" off) (i : TileIndex [rows,cols]) :
    (workOriginal90 rest rows cols s group a).val.mem "vbmm_11" (address90 group i) =
      (workCandidate90 rest rows cols t group b).val.mem "candidate_vbmm_11" (address90 group i) := by
  simp only [workOriginal90,workCandidate90]
  erw [State.scatter_readback "vbmm_11" (address90 group) _ _ i (address90_injective group colsFit),
      State.scatter_readback "candidate_vbmm_11" (address90 group) _ _ i (address90_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal90 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_11" ∨ ∀ i : TileIndex [rows,cols], off≠address90 group i) :
    (workOriginal90 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal90]
  exact State.scatter_frame "vbmm_11" (address90 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate90 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate90 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_11" ∨ ∀ i : TileIndex [rows,cols], off≠address90 group i) :
    (workCandidate90 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate90]
  exact State.scatter_frame "candidate_vbmm_11" (address90 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues90
#axiomsClean matrixFrameOriginal90
#axiomsClean matrixFrameCandidate90
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written90 : RegionPair := ⟨"vbmm_11","candidate_vbmm_11",196608⟩


private theorem blockAddress90 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 192 128 off inside).1.val*128+
      (DenseTile.matrixIndex 192 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 192 128 off inside

structure MatrixProgress90 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal90 192 128 a
  axesB : AxesCandidate90 192 128 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_11" i=b.mem "candidate_vbmm_11" i
  frameA : ∀ (r : RegionName) i, written90.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written90.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal90 prepareCandidate90 workOriginal90 workCandidate90 in
theorem pairedStage90 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_21 : 196608 ≤ limits "vto_copy_21") (cap_vmul_22 : 131072 ≤ limits "vmul_22") (cap_candidate_vto_copy_21 : 196608 ≤ limits "candidate_vto_copy_21") (cap_candidate_vmul_22 : 131072 ≤ limits "candidate_vmul_22") (cap_vbmm_11 : 196608 ≤ limits "vbmm_11") (cap_candidate_vbmm_11 : 196608 ≤ limits "candidate_vbmm_11") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_21" off = t.mem "candidate_vto_copy_21" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_22" off = t.mem "candidate_vmul_22" off) :
    ∃ a b, StageResult (model rest) limits original90.surfaceBody candidate90.surfaceBody written90 s t a b := by
  let a := prepareOriginal90 rest 192 128 s
  let b := prepareCandidate90 rest 192 128 t
  have tracedA : Trace (model rest) limits (startOriginal90 192 128) s a.val :=
    ⟨a.property,safePrepareOriginal90 rest 192 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate90 192 128) t b.val :=
    ⟨b.property,safePrepareCandidate90 rest 192 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal90
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate90
    rfl
  have axesA := preparedOriginal90 rest 192 128 s
  have axesB := preparedCandidate90 rest 192 128 t
  have progress : MatrixProgress90 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress90 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal90 192 128) (p.setReg "r90_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate90 192 128) (q.setReg "r90_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress90 s t (g+1) c d := by
    let c := workOriginal90 rest 192 128 p g known.axesA
    let d := workCandidate90 rest 192 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal90 192 128) (p.setReg "r90_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal90 rest 192 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_21 cap_vmul_22 cap_vbmm_11⟩
    have nextB : Trace (model rest) limits (bodyCandidate90 192 128) (q.setReg "r90_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate90 rest 192 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_21 cap_candidate_vmul_22 cap_candidate_vbmm_11⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_21" i = q.mem "candidate_vto_copy_21" i := by
      rw [known.frameA "vto_copy_21" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_21" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 131072) : p.mem "vmul_22" i = q.mem "candidate_vmul_22" i := by
      rw [known.frameA "vmul_22" i (Or.inl (by decide)),known.frameB "candidate_vmul_22" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal90 rest 192 128 p g known.axesA,
      stableAxesCandidate90 rest 192 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [192,128]) : off≠address90 g i := by unfold address90; omega
        rw [matrixFrameOriginal90 rest 192 128 p g known.axesA "vbmm_11" off (Or.inr outside),
            matrixFrameCandidate90 rest 192 128 q g known.axesB "candidate_vbmm_11" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 192 128 localOff localBound
        have address : address90 g i=off := by
          unfold address90
          have localEq := blockAddress90 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues90 rest 192 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_11" ∨ ∀ i : TileIndex [192,128], off≠address90 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address90
          change 196608 ≤ off at h
          omega
      exact (matrixFrameOriginal90 rest 192 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_11" ∨ ∀ i : TileIndex [192,128], off≠address90 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address90
          change 196608 ≤ off at h
          omega
      exact (matrixFrameCandidate90 rest 192 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r90_group" 8
    (bodyOriginal90 192 128) (bodyCandidate90 192 128) (MatrixProgress90 s t) advance a.val b.val progress
  rw [←widthOriginal90_exact,←widthCandidate90_exact,splitOriginal90,splitCandidate90]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage90
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
