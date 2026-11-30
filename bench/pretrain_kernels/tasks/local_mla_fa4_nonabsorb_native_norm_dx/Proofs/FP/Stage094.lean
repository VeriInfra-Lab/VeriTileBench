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

def widthOriginal94 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  let vmul_22_ptr : RegionName := "vmul_22"
  let vbmm_13_ptr : RegionName := "vbmm_13"
  triton {
    r94_row = tl.arange($(rows))
    r94_col = tl.arange($(cols))
    r94_lane = tl.arange($(128))
    for r94_group in range($(8)) {
      r94_left = tl.load($(vmul_22_ptr) + (((((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) % $(128))), dtype=tl.float32)
      r94_right = tl.load($(vto_copy_21_ptr) + (((((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) % $(128)) * $(192)) + (((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r94_value = tl.dot(r94_left, r94_right)
      r94_value = r94_value.to(tl.float32)
      tl.store($(vbmm_13_ptr) + ((r94_group * $(24576)) + (r94_row[:, None] * $(192)) + r94_col[None, :]), r94_value)
    }
  }

theorem widthOriginal94_exact : widthOriginal94 128 192=original94 := rfl

def startOriginal94 (rows cols : Nat) := (widthOriginal94 rows cols).surfaceBody.take 3

def bodyOriginal94 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal94 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal94 (rows cols : Nat) :
    (widthOriginal94 rows cols).surfaceBody = startOriginal94 rows cols ++
      [.forRangeDyn "r94_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal94 rows cols)] := rfl

structure AxesOriginal94 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r94_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r94_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r94_lane"=some (fun i=>i.1.val)

def prepareOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal94 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal94,widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal94 rows cols (prepareOriginal94 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal94,State.setReg]

theorem safePrepareOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal94 rows cols) s := by
  simp [startOriginal94,widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal94 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal94 rows cols) (s.setReg "r94_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal94,widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal94 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "vmul_22") (source1 : 196608≤b "vto_copy_21") (out : 196608≤b "vbmm_13") :
    Safety.traceSafeList (model rest) b (bodyOriginal94 rows cols) (s.setReg "r94_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal94,widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal94 rows cols s) :
    AxesOriginal94 rows cols (workOriginal94 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal94,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal94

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

def widthCandidate94 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vbmm_13_ptr : RegionName := "candidate_vbmm_13"
  triton {
    r94_row = tl.arange($(rows))
    r94_col = tl.arange($(cols))
    r94_lane = tl.arange($(128))
    for r94_group in range($(8)) {
      r94_left = tl.load($(candidate_vmul_22_ptr) + (((((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r94_group % $(8)) * $(16384)) + (r94_row[:, None] * $(128)) + r94_lane[None, :]) % $(128))), dtype=tl.float32)
      r94_right = tl.load($(candidate_vto_copy_21_ptr) + (((((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) % $(128)) * $(192)) + (((((r94_group % $(8)) * $(24576)) + (r94_col[None, :] * $(128)) + r94_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r94_value = tl.dot(r94_left, r94_right)
      r94_value = r94_value.to(tl.float32)
      tl.store($(candidate_vbmm_13_ptr) + ((r94_group * $(24576)) + (r94_row[:, None] * $(192)) + r94_col[None, :]), r94_value)
    }
  }

theorem widthCandidate94_exact : widthCandidate94 128 192=candidate94 := rfl

def startCandidate94 (rows cols : Nat) := (widthCandidate94 rows cols).surfaceBody.take 3

def bodyCandidate94 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate94 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate94 (rows cols : Nat) :
    (widthCandidate94 rows cols).surfaceBody = startCandidate94 rows cols ++
      [.forRangeDyn "r94_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate94 rows cols)] := rfl

structure AxesCandidate94 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r94_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r94_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r94_lane"=some (fun i=>i.1.val)

def prepareCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate94 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate94,widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate94 rows cols (prepareCandidate94 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate94,State.setReg]

theorem safePrepareCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate94 rows cols) s := by
  simp [startCandidate94,widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate94 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate94 rows cols) (s.setReg "r94_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate94,widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate94 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vmul_22") (source1 : 196608≤b "candidate_vto_copy_21") (out : 196608≤b "candidate_vbmm_13") :
    Safety.traceSafeList (model rest) b (bodyCandidate94 rows cols) (s.setReg "r94_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate94,widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate94 rows cols s) :
    AxesCandidate94 rows cols (workCandidate94 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate94,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate94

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

def address94 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*192+i.2.1.val

theorem address94_injective {rows cols : Nat} (group : Nat) (fit : cols≤192) :
    Function.Injective (@address94 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address94 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues94 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal94 rows cols s) (b : AxesCandidate94 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤192)
    (same0 : ∀ off, off<131072 → s.mem "vmul_22" off=t.mem "candidate_vmul_22" off) (same1 : ∀ off, off<196608 → s.mem "vto_copy_21" off=t.mem "candidate_vto_copy_21" off) (i : TileIndex [rows,cols]) :
    (workOriginal94 rest rows cols s group a).val.mem "vbmm_13" (address94 group i) =
      (workCandidate94 rest rows cols t group b).val.mem "candidate_vbmm_13" (address94 group i) := by
  simp only [workOriginal94,workCandidate94]
  erw [State.scatter_readback "vbmm_13" (address94 group) _ _ i (address94_injective group colsFit),
      State.scatter_readback "candidate_vbmm_13" (address94 group) _ _ i (address94_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal94 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_13" ∨ ∀ i : TileIndex [rows,cols], off≠address94 group i) :
    (workOriginal94 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal94]
  exact State.scatter_frame "vbmm_13" (address94 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate94 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate94 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_13" ∨ ∀ i : TileIndex [rows,cols], off≠address94 group i) :
    (workCandidate94 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate94]
  exact State.scatter_frame "candidate_vbmm_13" (address94 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues94
#axiomsClean matrixFrameOriginal94
#axiomsClean matrixFrameCandidate94
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written94 : RegionPair := ⟨"vbmm_13","candidate_vbmm_13",196608⟩


private theorem blockAddress94 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 128 192 off inside).1.val*192+
      (DenseTile.matrixIndex 128 192 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 192 off inside

structure MatrixProgress94 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal94 128 192 a
  axesB : AxesCandidate94 128 192 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_13" i=b.mem "candidate_vbmm_13" i
  frameA : ∀ (r : RegionName) i, written94.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written94.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal94 prepareCandidate94 workOriginal94 workCandidate94 in
theorem pairedStage94 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_22 : 131072 ≤ limits "vmul_22") (cap_vto_copy_21 : 196608 ≤ limits "vto_copy_21") (cap_candidate_vmul_22 : 131072 ≤ limits "candidate_vmul_22") (cap_candidate_vto_copy_21 : 196608 ≤ limits "candidate_vto_copy_21") (cap_vbmm_13 : 196608 ≤ limits "vbmm_13") (cap_candidate_vbmm_13 : 196608 ≤ limits "candidate_vbmm_13") (same0 : ∀ off, off < 131072 → s.mem "vmul_22" off = t.mem "candidate_vmul_22" off) (same1 : ∀ off, off < 196608 → s.mem "vto_copy_21" off = t.mem "candidate_vto_copy_21" off) :
    ∃ a b, StageResult (model rest) limits original94.surfaceBody candidate94.surfaceBody written94 s t a b := by
  let a := prepareOriginal94 rest 128 192 s
  let b := prepareCandidate94 rest 128 192 t
  have tracedA : Trace (model rest) limits (startOriginal94 128 192) s a.val :=
    ⟨a.property,safePrepareOriginal94 rest 128 192 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate94 128 192) t b.val :=
    ⟨b.property,safePrepareCandidate94 rest 128 192 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal94
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate94
    rfl
  have axesA := preparedOriginal94 rest 128 192 s
  have axesB := preparedCandidate94 rest 128 192 t
  have progress : MatrixProgress94 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress94 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal94 128 192) (p.setReg "r94_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate94 128 192) (q.setReg "r94_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress94 s t (g+1) c d := by
    let c := workOriginal94 rest 128 192 p g known.axesA
    let d := workCandidate94 rest 128 192 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal94 128 192) (p.setReg "r94_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal94 rest 128 192 p g known.axesA limits (by decide) (by decide) inside cap_vmul_22 cap_vto_copy_21 cap_vbmm_13⟩
    have nextB : Trace (model rest) limits (bodyCandidate94 128 192) (q.setReg "r94_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate94 rest 128 192 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vmul_22 cap_candidate_vto_copy_21 cap_candidate_vbmm_13⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vmul_22" i = q.mem "candidate_vmul_22" i := by
      rw [known.frameA "vmul_22" i (Or.inl (by decide)),known.frameB "candidate_vmul_22" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_21" i = q.mem "candidate_vto_copy_21" i := by
      rw [known.frameA "vto_copy_21" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_21" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal94 rest 128 192 p g known.axesA,
      stableAxesCandidate94 rest 128 192 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [128,192]) : off≠address94 g i := by unfold address94; omega
        rw [matrixFrameOriginal94 rest 128 192 p g known.axesA "vbmm_13" off (Or.inr outside),
            matrixFrameCandidate94 rest 128 192 q g known.axesB "candidate_vbmm_13" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 192 localOff localBound
        have address : address94 g i=off := by
          unfold address94
          have localEq := blockAddress94 localOff localBound
          change i.1.val*192+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues94 rest 128 192 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_13" ∨ ∀ i : TileIndex [128,192], off≠address94 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address94
          change 196608 ≤ off at h
          omega
      exact (matrixFrameOriginal94 rest 128 192 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_13" ∨ ∀ i : TileIndex [128,192], off≠address94 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address94
          change 196608 ≤ off at h
          omega
      exact (matrixFrameCandidate94 rest 128 192 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r94_group" 8
    (bodyOriginal94 128 192) (bodyCandidate94 128 192) (MatrixProgress94 s t) advance a.val b.val progress
  rw [←widthOriginal94_exact,←widthCandidate94_exact,splitOriginal94,splitCandidate94]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage94
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
