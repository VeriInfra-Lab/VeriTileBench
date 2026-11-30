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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

/-- Physical strides of the p=192, q=1,536 dot operand. -/
structure MatrixLayout145 where
  headWidth : Nat
  headStride : Nat
  tokenStride : Nat
  batchStride : Nat

private def fixedLayout145 : MatrixLayout145 := ⟨192, 24576, 1536, 196608⟩

def widthOriginal145 (rows cols lanes : Nat) (layout : MatrixLayout145) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vcat_5_ptr : RegionName := "vcat_5"
  let vmm_6_ptr : RegionName := "vmm_6"
  triton {
    r145_row = tl.arange($(rows))
    r145_col = tl.arange($(cols))
    r145_lane = tl.arange($(lanes))
    r145_left = tl.load($(vcat_5_ptr) + ((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.tokenStride)) + (((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) % $(layout.tokenStride))) / $(layout.headWidth)) % $(8)) * $(layout.headStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.headWidth)) + (((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.tokenStride)) + (((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) % $(layout.tokenStride))) % $(layout.headWidth))), dtype=tl.bfloat16)
    r145_right = tl.load($(vto_copy_2_ptr) + (((r145_lane[:, None] % $(layout.tokenStride)) * $(256)) + (r145_col[None, :] % $(256))), dtype=tl.bfloat16)
    r145_value = tl.dot(r145_left, r145_right)
    r145_value = r145_value.to(tl.bfloat16)
    tl.store($(vmm_6_ptr) + ((r145_row[:, None] * $(256)) + r145_col[None, :]), r145_value)
  }

theorem widthOriginal145_exact : widthOriginal145 256 256 1536 fixedLayout145=original145 := rfl

def startOriginal145 (rows cols lanes : Nat) (layout : MatrixLayout145) := (widthOriginal145 rows cols lanes layout).surfaceBody.take 3

def bodyOriginal145 (rows cols lanes : Nat) (layout : MatrixLayout145) := (widthOriginal145 rows cols lanes layout).surfaceBody.drop 3

theorem splitOriginal145 (rows cols lanes : Nat) (layout : MatrixLayout145) :
    (widthOriginal145 rows cols lanes layout).surfaceBody = startOriginal145 rows cols lanes layout ++ bodyOriginal145 rows cols lanes layout := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal145 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r145_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r145_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r145_lane"=some (fun i=>i.1.val)

def prepareOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal145 rows cols lanes layout) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal145,widthOriginal145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) :
    AxesOriginal145 rows cols lanes (prepareOriginal145 rest rows cols lanes layout s).val := by
  constructor <;> simp [prepareOriginal145,State.setReg]

theorem safePrepareOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal145 rows cols lanes layout) s := by
  simp [startOriginal145,widthOriginal145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (axes : AxesOriginal145 rows cols lanes s) :
    {t : State Word // run (model rest) (bodyOriginal145 rows cols lanes layout) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal145,widthOriginal145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (axes : AxesOriginal145 rows cols lanes s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (lanesFit : lanes≤1536) (physical : layout = fixedLayout145)
    (source0 : 393216≤b "vcat_5") (source1 : 393216≤b "vto_copy_2") (out : 65536≤b "vmm_6") :
    Safety.traceSafeList (model rest) b (bodyOriginal145 rows cols lanes layout) s := by
  simp [bodyOriginal145,widthOriginal145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  rw [physical]
  dsimp only [fixedLayout145]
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

#axiomsClean safeWorkOriginal145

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate145 (rows cols lanes : Nat) (layout : MatrixLayout145) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  triton {
    r145_row = tl.arange($(rows))
    r145_col = tl.arange($(cols))
    r145_lane = tl.arange($(lanes))
    r145_left = tl.load($(candidate_vcat_5_ptr) + ((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.tokenStride)) + (((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) % $(layout.tokenStride))) / $(layout.headWidth)) % $(8)) * $(layout.headStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.headWidth)) + (((((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.batchStride)) % $(2)) * $(layout.batchStride)) + (((((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) / $(layout.tokenStride)) % $(128)) * $(layout.tokenStride)) + (((r145_row[:, None] * $(layout.tokenStride)) + r145_lane[None, :]) % $(layout.tokenStride))) % $(layout.headWidth))), dtype=tl.bfloat16)
    r145_right = tl.load($(candidate_vto_copy_2_ptr) + (((r145_lane[:, None] % $(layout.tokenStride)) * $(256)) + (r145_col[None, :] % $(256))), dtype=tl.bfloat16)
    r145_value = tl.dot(r145_left, r145_right)
    r145_value = r145_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_6_ptr) + ((r145_row[:, None] * $(256)) + r145_col[None, :]), r145_value)
  }

theorem widthCandidate145_exact : widthCandidate145 256 256 1536 fixedLayout145=candidate145 := rfl

def startCandidate145 (rows cols lanes : Nat) (layout : MatrixLayout145) := (widthCandidate145 rows cols lanes layout).surfaceBody.take 3

def bodyCandidate145 (rows cols lanes : Nat) (layout : MatrixLayout145) := (widthCandidate145 rows cols lanes layout).surfaceBody.drop 3

theorem splitCandidate145 (rows cols lanes : Nat) (layout : MatrixLayout145) :
    (widthCandidate145 rows cols lanes layout).surfaceBody = startCandidate145 rows cols lanes layout ++ bodyCandidate145 rows cols lanes layout := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate145 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r145_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r145_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r145_lane"=some (fun i=>i.1.val)

def prepareCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate145 rows cols lanes layout) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate145,widthCandidate145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) :
    AxesCandidate145 rows cols lanes (prepareCandidate145 rest rows cols lanes layout s).val := by
  constructor <;> simp [prepareCandidate145,State.setReg]

theorem safePrepareCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate145 rows cols lanes layout) s := by
  simp [startCandidate145,widthCandidate145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (axes : AxesCandidate145 rows cols lanes s) :
    {t : State Word // run (model rest) (bodyCandidate145 rows cols lanes layout) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate145,widthCandidate145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word) (axes : AxesCandidate145 rows cols lanes s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (lanesFit : lanes≤1536) (physical : layout = fixedLayout145)
    (source0 : 393216≤b "candidate_vcat_5") (source1 : 393216≤b "candidate_vto_copy_2") (out : 65536≤b "candidate_vmm_6") :
    Safety.traceSafeList (model rest) b (bodyCandidate145 rows cols lanes layout) s := by
  simp [bodyCandidate145,widthCandidate145,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  rw [physical]
  dsimp only [fixedLayout145]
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

#axiomsClean safeWorkCandidate145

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address145 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*256+i.2.1.val

theorem address145_injective {rows cols : Nat} (fit : cols≤256) :
    Function.Injective (@address145 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address145 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s t : State Word)
    (a : AxesOriginal145 rows cols lanes s) (b : AxesCandidate145 rows cols lanes t)
    (rowsFit : rows≤256) (colsFit : cols≤256) (lanesFit : lanes≤1536) (physical : layout = fixedLayout145)
    (same0 : ∀ off, off<393216 → s.mem "vcat_5" off=t.mem "candidate_vcat_5" off) (same1 : ∀ off, off<393216 → s.mem "vto_copy_2" off=t.mem "candidate_vto_copy_2" off) (i : TileIndex [rows,cols]) :
    (workOriginal145 rest rows cols lanes layout s a).val.mem "vmm_6" (address145 i) =
      (workCandidate145 rest rows cols lanes layout t b).val.mem "candidate_vmm_6" (address145 i) := by
  simp only [workOriginal145,workCandidate145]
  erw [State.scatter_readback "vmm_6" (address145) _ _ i (address145_injective colsFit),
      State.scatter_readback "candidate_vmm_6" (address145) _ _ i (address145_injective colsFit)]
  rw [physical]
  dsimp only [fixedLayout145]
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word)
    (axes : AxesOriginal145 rows cols lanes s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_6" ∨ ∀ i : TileIndex [rows,cols], off≠address145 i) :
    (workOriginal145 rest rows cols lanes layout s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal145]
  exact State.scatter_frame "vmm_6" (address145) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate145 (rest : Algebra Word) (rows cols lanes : Nat) (layout : MatrixLayout145) (s : State Word)
    (axes : AxesCandidate145 rows cols lanes s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_6" ∨ ∀ i : TileIndex [rows,cols], off≠address145 i) :
    (workCandidate145 rest rows cols lanes layout s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate145]
  exact State.scatter_frame "candidate_vmm_6" (address145) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues145
#axiomsClean matrixFrameOriginal145
#axiomsClean matrixFrameCandidate145
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written145 : RegionPair := ⟨"vmm_6","candidate_vmm_6",65536⟩

attribute [local irreducible] prepareOriginal145 prepareCandidate145 workOriginal145 workCandidate145 in
theorem pairedMatrixAt145 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows lanes : Nat) (layout : MatrixLayout145) (fit : rows≤256) (laneFit : lanes≤1536)
    (physical : layout = fixedLayout145) (cap_vcat_5 : 393216 ≤ limits "vcat_5") (cap_vto_copy_2 : 393216 ≤ limits "vto_copy_2") (cap_candidate_vcat_5 : 393216 ≤ limits "candidate_vcat_5") (cap_candidate_vto_copy_2 : 393216 ≤ limits "candidate_vto_copy_2") (cap_vmm_6 : 65536 ≤ limits "vmm_6") (cap_candidate_vmm_6 : 65536 ≤ limits "candidate_vmm_6") (same0 : ∀ off, off < 393216 → s.mem "vcat_5" off = t.mem "candidate_vcat_5" off) (same1 : ∀ off, off < 393216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal145 rows 256 lanes layout).surfaceBody (widthCandidate145 rows 256 lanes layout).surfaceBody
      ⟨"vmm_6","candidate_vmm_6",rows*256⟩ s t a b := by
  let a := prepareOriginal145 rest rows 256 lanes layout s
  let b := prepareCandidate145 rest rows 256 lanes layout t
  have tracedA : Trace (model rest) limits (startOriginal145 rows 256 lanes layout) s a.val :=
    ⟨a.property,safePrepareOriginal145 rest rows 256 lanes layout s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate145 rows 256 lanes layout) t b.val :=
    ⟨b.property,safePrepareCandidate145 rest rows 256 lanes layout t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal145; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate145; rfl
  have axesA := preparedOriginal145 rest rows 256 lanes layout s
  have axesB := preparedCandidate145 rest rows 256 lanes layout t
  have related0 (i : Nat) (inside : i < 393216) : a.val.mem "vcat_5" i = b.val.mem "candidate_vcat_5" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 393216) : a.val.mem "vto_copy_2" i = b.val.mem "candidate_vto_copy_2" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal145 rest rows 256 lanes layout a.val axesA
  let d := workCandidate145 rest rows 256 lanes layout b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal145 rows 256 lanes layout) a.val c.val :=
    ⟨c.property, safeWorkOriginal145 rest rows 256 lanes layout a.val axesA limits fit (Nat.le_refl _) laneFit physical cap_vcat_5 cap_vto_copy_2 cap_vmm_6⟩
  have nextB : Trace (model rest) limits (bodyCandidate145 rows 256 lanes layout) b.val d.val :=
    ⟨d.property, safeWorkCandidate145 rest rows 256 lanes layout b.val axesB limits fit (Nat.le_refl _) laneFit physical cap_candidate_vcat_5 cap_candidate_vto_copy_2 cap_candidate_vmm_6⟩
  rw [splitOriginal145,splitCandidate145]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 256 off inside
    have addr : address145 i=off := by
      simpa only [address145,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 256 off inside
    rw [←addr]
    exact matrixValues145 rest rows 256 lanes layout a.val b.val axesA axesB fit (Nat.le_refl _) laneFit physical related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_6" ∨ ∀ i : TileIndex [rows,256], off≠address145 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address145
        change rows * 256 ≤ off at h
        omega
    exact (matrixFrameOriginal145 rest rows 256 lanes layout a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_6" ∨ ∀ i : TileIndex [rows,256], off≠address145 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address145
        change rows * 256 ≤ off at h
        omega
    exact (matrixFrameCandidate145 rest rows 256 lanes layout b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage145 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_5 : 393216 ≤ limits "vcat_5") (cap_vto_copy_2 : 393216 ≤ limits "vto_copy_2") (cap_candidate_vcat_5 : 393216 ≤ limits "candidate_vcat_5") (cap_candidate_vto_copy_2 : 393216 ≤ limits "candidate_vto_copy_2") (cap_vmm_6 : 65536 ≤ limits "vmm_6") (cap_candidate_vmm_6 : 65536 ≤ limits "candidate_vmm_6") (same0 : ∀ off, off < 393216 → s.mem "vcat_5" off = t.mem "candidate_vcat_5" off) (same1 : ∀ off, off < 393216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ a b, StageResult (model rest) limits original145.surfaceBody candidate145.surfaceBody written145 s t a b := by
  simpa only [widthOriginal145_exact,widthCandidate145_exact,written145] using
    pairedMatrixAt145 rest limits s t 256 1536 fixedLayout145 (Nat.le_refl _) (Nat.le_refl _) rfl cap_vcat_5 cap_vto_copy_2 cap_candidate_vcat_5 cap_candidate_vto_copy_2 cap_vmm_6 cap_candidate_vmm_6 same0 same1

#axiomsClean pairedMatrixAt145
#axiomsClean pairedStage145
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
