import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal29 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vmul_11_ptr : RegionName := "vmul_11"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r29_row = tl.arange($(rows))
    r29_col = tl.arange($(cols))
    r29_lane = tl.arange($(16))
    r29_left = tl.load($(vmul_11_ptr) + ((((((r29_row[:, None] * $(16)) + r29_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r29_row[:, None] * $(16)) + r29_lane[None, :]) / $(16)) % $(4096)) * $(16)) + (((r29_row[:, None] * $(16)) + r29_lane[None, :]) % $(16))), dtype=tl.float32)
    r29_right = tl.load($(input1_ptr) + (((r29_lane[:, None] % $(16)) * $(16384)) + (r29_col[None, :] % $(16384))), dtype=tl.float32)
    r29_value = tl.dot(r29_left, r29_right)
    r29_value = r29_value.to(tl.float32)
    tl.store($(vmm_1_ptr) + ((r29_row[:, None] * $(16384)) + r29_col[None, :]), r29_value)
  }

theorem widthOriginal29_exact : widthOriginal29 8192 16384=original29 := rfl

def startOriginal29 (rows cols : Nat) := (widthOriginal29 rows cols).surfaceBody.take 3

def bodyOriginal29 (rows cols : Nat) := (widthOriginal29 rows cols).surfaceBody.drop 3

theorem splitOriginal29 (rows cols : Nat) :
    (widthOriginal29 rows cols).surfaceBody = startOriginal29 rows cols ++ bodyOriginal29 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal29 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r29_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r29_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [16] "r29_lane"=some (fun i=>i.1.val)

def prepareOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal29,widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal29 rows cols (prepareOriginal29 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal29,State.setReg]

theorem safePrepareOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal29 rows cols) s := by
  simp [startOriginal29,widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal29 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal29,widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal29 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (source0 : 131072≤b "vmul_11") (source1 : 262144≤b "input1") (out : 134217728≤b "vmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal29 rows cols) s := by
  simp [bodyOriginal29,widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal29

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate29 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r29_row = tl.arange($(rows))
    r29_col = tl.arange($(cols))
    r29_lane = tl.arange($(16))
    r29_left = tl.load($(candidate_vmul_11_ptr) + ((((((r29_row[:, None] * $(16)) + r29_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r29_row[:, None] * $(16)) + r29_lane[None, :]) / $(16)) % $(4096)) * $(16)) + (((r29_row[:, None] * $(16)) + r29_lane[None, :]) % $(16))), dtype=tl.float32)
    r29_right = tl.load($(input1_ptr) + (((r29_lane[:, None] % $(16)) * $(16384)) + (r29_col[None, :] % $(16384))), dtype=tl.float32)
    r29_value = tl.dot(r29_left, r29_right)
    r29_value = r29_value.to(tl.float32)
    tl.store($(candidate_vmm_1_ptr) + ((r29_row[:, None] * $(16384)) + r29_col[None, :]), r29_value)
  }

theorem widthCandidate29_exact : widthCandidate29 8192 16384=candidate29 := rfl

def startCandidate29 (rows cols : Nat) := (widthCandidate29 rows cols).surfaceBody.take 3

def bodyCandidate29 (rows cols : Nat) := (widthCandidate29 rows cols).surfaceBody.drop 3

theorem splitCandidate29 (rows cols : Nat) :
    (widthCandidate29 rows cols).surfaceBody = startCandidate29 rows cols ++ bodyCandidate29 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate29 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r29_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r29_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [16] "r29_lane"=some (fun i=>i.1.val)

def prepareCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate29 rows cols (prepareCandidate29 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate29,State.setReg]

theorem safePrepareCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate29 rows cols) s := by
  simp [startCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate29 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate29 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (source0 : 131072≤b "candidate_vmul_11") (source1 : 262144≤b "input1") (out : 134217728≤b "candidate_vmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate29 rows cols) s := by
  simp [bodyCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate29

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address29 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*16384+i.2.1.val

theorem address29_injective {rows cols : Nat} (fit : cols≤16384) :
    Function.Injective (@address29 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address29 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues29 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal29 rows cols s) (b : AxesCandidate29 rows cols t)
    (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (same0 : ∀ off, off<131072 → s.mem "vmul_11" off=t.mem "candidate_vmul_11" off) (same1 : ∀ off, off<262144 → s.mem "input1" off=t.mem "input1" off) (i : TileIndex [rows,cols]) :
    (workOriginal29 rest rows cols s a).val.mem "vmm_1" (address29 i) =
      (workCandidate29 rest rows cols t b).val.mem "candidate_vmm_1" (address29 i) := by
  simp only [workOriginal29,workCandidate29]
  erw [State.scatter_readback "vmm_1" (address29) _ _ i (address29_injective colsFit),
      State.scatter_readback "candidate_vmm_1" (address29) _ _ i (address29_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal29 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal29 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address29 i) :
    (workOriginal29 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal29]
  exact State.scatter_frame "vmm_1" (address29) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate29 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address29 i) :
    (workCandidate29 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate29]
  exact State.scatter_frame "candidate_vmm_1" (address29) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues29
#axiomsClean matrixFrameOriginal29
#axiomsClean matrixFrameCandidate29
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written29 : RegionPair := ⟨"vmm_1","candidate_vmm_1",134217728⟩

attribute [local irreducible] prepareOriginal29 prepareCandidate29 workOriginal29 workCandidate29 in
theorem pairedMatrixAt29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤8192) (cap_vmul_11 : 131072 ≤ limits "vmul_11") (cap_input1 : 262144 ≤ limits "input1") (cap_candidate_vmul_11 : 131072 ≤ limits "candidate_vmul_11") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 131072 → s.mem "vmul_11" off = t.mem "candidate_vmul_11" off) (same1 : ∀ off, off < 262144 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal29 rows 16384).surfaceBody (widthCandidate29 rows 16384).surfaceBody
      ⟨"vmm_1","candidate_vmm_1",rows*16384⟩ s t a b := by
  let a := prepareOriginal29 rest rows 16384 s
  let b := prepareCandidate29 rest rows 16384 t
  have tracedA : Trace (model rest) limits (startOriginal29 rows 16384) s a.val :=
    ⟨a.property,safePrepareOriginal29 rest rows 16384 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate29 rows 16384) t b.val :=
    ⟨b.property,safePrepareCandidate29 rest rows 16384 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal29; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate29; rfl
  have axesA := preparedOriginal29 rest rows 16384 s
  have axesB := preparedCandidate29 rest rows 16384 t
  have related0 (i : Nat) (inside : i < 131072) : a.val.mem "vmul_11" i = b.val.mem "candidate_vmul_11" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 262144) : a.val.mem "input1" i = b.val.mem "input1" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal29 rest rows 16384 a.val axesA
  let d := workCandidate29 rest rows 16384 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal29 rows 16384) a.val c.val :=
    ⟨c.property, safeWorkOriginal29 rest rows 16384 a.val axesA limits fit (Nat.le_refl _) cap_vmul_11 cap_input1 cap_vmm_1⟩
  have nextB : Trace (model rest) limits (bodyCandidate29 rows 16384) b.val d.val :=
    ⟨d.property, safeWorkCandidate29 rest rows 16384 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vmul_11 cap_input1 cap_candidate_vmm_1⟩
  rw [splitOriginal29,splitCandidate29]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 16384 off inside
    have addr : address29 i=off := by
      simpa only [address29,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 16384 off inside
    rw [←addr]
    exact matrixValues29 rest rows 16384 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,16384], off≠address29 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address29
        change rows * 16384 ≤ off at h
        omega
    exact (matrixFrameOriginal29 rest rows 16384 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,16384], off≠address29 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address29
        change rows * 16384 ≤ off at h
        omega
    exact (matrixFrameCandidate29 rest rows 16384 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_11 : 131072 ≤ limits "vmul_11") (cap_input1 : 262144 ≤ limits "input1") (cap_candidate_vmul_11 : 131072 ≤ limits "candidate_vmul_11") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 131072 → s.mem "vmul_11" off = t.mem "candidate_vmul_11" off) (same1 : ∀ off, off < 262144 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits original29.surfaceBody candidate29.surfaceBody written29 s t a b := by
  simpa only [widthOriginal29_exact,widthCandidate29_exact,written29] using
    pairedMatrixAt29 rest limits s t 8192 (Nat.le_refl _) cap_vmul_11 cap_input1 cap_candidate_vmul_11 cap_vmm_1 cap_candidate_vmm_1 same0 same1

#axiomsClean pairedMatrixAt29
#axiomsClean pairedStage29
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
