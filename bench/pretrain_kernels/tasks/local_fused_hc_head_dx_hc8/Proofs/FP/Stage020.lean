import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal20 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vmul_7_ptr : RegionName := "vmul_7"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r20_row = tl.arange($(rows))
    r20_col = tl.arange($(cols))
    r20_lane = tl.arange($(8))
    r20_left = tl.load($(vmul_7_ptr) + ((((((r20_row[:, None] * $(8)) + r20_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r20_row[:, None] * $(8)) + r20_lane[None, :]) / $(8)) % $(4096)) * $(8)) + (((r20_row[:, None] * $(8)) + r20_lane[None, :]) % $(8))), dtype=tl.float32)
    r20_right = tl.load($(input1_ptr) + (((r20_lane[:, None] % $(8)) * $(16384)) + (r20_col[None, :] % $(16384))), dtype=tl.float32)
    r20_value = tl.dot(r20_left, r20_right)
    r20_value = r20_value.to(tl.float32)
    tl.store($(vmm_1_ptr) + ((r20_row[:, None] * $(16384)) + r20_col[None, :]), r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 8192 16384=original20 := rfl

def startOriginal20 (rows cols : Nat) := (widthOriginal20 rows cols).surfaceBody.take 3

def bodyOriginal20 (rows cols : Nat) := (widthOriginal20 rows cols).surfaceBody.drop 3

theorem splitOriginal20 (rows cols : Nat) :
    (widthOriginal20 rows cols).surfaceBody = startOriginal20 rows cols ++ bodyOriginal20 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal20 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r20_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r20_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8] "r20_lane"=some (fun i=>i.1.val)

def prepareOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal20 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal20,widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal20 rows cols (prepareOriginal20 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal20,State.setReg]

theorem safePrepareOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal20 rows cols) s := by
  simp [startOriginal20,widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal20 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal20 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal20,widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal20 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (source0 : 65536≤b "vmul_7") (source1 : 131072≤b "input1") (out : 134217728≤b "vmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal20 rows cols) s := by
  simp [bodyOriginal20,widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal20

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate20 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r20_row = tl.arange($(rows))
    r20_col = tl.arange($(cols))
    r20_lane = tl.arange($(8))
    r20_left = tl.load($(candidate_vmul_7_ptr) + ((((((r20_row[:, None] * $(8)) + r20_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r20_row[:, None] * $(8)) + r20_lane[None, :]) / $(8)) % $(4096)) * $(8)) + (((r20_row[:, None] * $(8)) + r20_lane[None, :]) % $(8))), dtype=tl.float32)
    r20_right = tl.load($(input1_ptr) + (((r20_lane[:, None] % $(8)) * $(16384)) + (r20_col[None, :] % $(16384))), dtype=tl.float32)
    r20_value = tl.dot(r20_left, r20_right)
    r20_value = r20_value.to(tl.float32)
    tl.store($(candidate_vmm_1_ptr) + ((r20_row[:, None] * $(16384)) + r20_col[None, :]), r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 8192 16384=candidate20 := rfl

def startCandidate20 (rows cols : Nat) := (widthCandidate20 rows cols).surfaceBody.take 3

def bodyCandidate20 (rows cols : Nat) := (widthCandidate20 rows cols).surfaceBody.drop 3

theorem splitCandidate20 (rows cols : Nat) :
    (widthCandidate20 rows cols).surfaceBody = startCandidate20 rows cols ++ bodyCandidate20 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate20 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r20_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r20_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8] "r20_lane"=some (fun i=>i.1.val)

def prepareCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate20 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate20 rows cols (prepareCandidate20 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate20,State.setReg]

theorem safePrepareCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate20 rows cols) s := by
  simp [startCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate20 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate20 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate20 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (source0 : 65536≤b "candidate_vmul_7") (source1 : 131072≤b "input1") (out : 134217728≤b "candidate_vmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate20 rows cols) s := by
  simp [bodyCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate20

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address20 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*16384+i.2.1.val

theorem address20_injective {rows cols : Nat} (fit : cols≤16384) :
    Function.Injective (@address20 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address20 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues20 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal20 rows cols s) (b : AxesCandidate20 rows cols t)
    (rowsFit : rows≤8192) (colsFit : cols≤16384)
    (same0 : ∀ off, off<65536 → s.mem "vmul_7" off=t.mem "candidate_vmul_7" off) (same1 : ∀ off, off<131072 → s.mem "input1" off=t.mem "input1" off) (i : TileIndex [rows,cols]) :
    (workOriginal20 rest rows cols s a).val.mem "vmm_1" (address20 i) =
      (workCandidate20 rest rows cols t b).val.mem "candidate_vmm_1" (address20 i) := by
  simp only [workOriginal20,workCandidate20]
  erw [State.scatter_readback "vmm_1" (address20) _ _ i (address20_injective colsFit),
      State.scatter_readback "candidate_vmm_1" (address20) _ _ i (address20_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal20 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal20 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address20 i) :
    (workOriginal20 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal20]
  exact State.scatter_frame "vmm_1" (address20) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate20 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate20 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address20 i) :
    (workCandidate20 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate20]
  exact State.scatter_frame "candidate_vmm_1" (address20) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues20
#axiomsClean matrixFrameOriginal20
#axiomsClean matrixFrameCandidate20
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written20 : RegionPair := ⟨"vmm_1","candidate_vmm_1",134217728⟩

attribute [local irreducible] prepareOriginal20 prepareCandidate20 workOriginal20 workCandidate20 in
theorem pairedMatrixAt20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤8192) (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_input1 : 131072 ≤ limits "input1") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 65536 → s.mem "vmul_7" off = t.mem "candidate_vmul_7" off) (same1 : ∀ off, off < 131072 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal20 rows 16384).surfaceBody (widthCandidate20 rows 16384).surfaceBody
      ⟨"vmm_1","candidate_vmm_1",rows*16384⟩ s t a b := by
  let a := prepareOriginal20 rest rows 16384 s
  let b := prepareCandidate20 rest rows 16384 t
  have tracedA : Trace (model rest) limits (startOriginal20 rows 16384) s a.val :=
    ⟨a.property,safePrepareOriginal20 rest rows 16384 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate20 rows 16384) t b.val :=
    ⟨b.property,safePrepareCandidate20 rest rows 16384 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal20; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate20; rfl
  have axesA := preparedOriginal20 rest rows 16384 s
  have axesB := preparedCandidate20 rest rows 16384 t
  have related0 (i : Nat) (inside : i < 65536) : a.val.mem "vmul_7" i = b.val.mem "candidate_vmul_7" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 131072) : a.val.mem "input1" i = b.val.mem "input1" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal20 rest rows 16384 a.val axesA
  let d := workCandidate20 rest rows 16384 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal20 rows 16384) a.val c.val :=
    ⟨c.property, safeWorkOriginal20 rest rows 16384 a.val axesA limits fit (Nat.le_refl _) cap_vmul_7 cap_input1 cap_vmm_1⟩
  have nextB : Trace (model rest) limits (bodyCandidate20 rows 16384) b.val d.val :=
    ⟨d.property, safeWorkCandidate20 rest rows 16384 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vmul_7 cap_input1 cap_candidate_vmm_1⟩
  rw [splitOriginal20,splitCandidate20]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 16384 off inside
    have addr : address20 i=off := by
      simpa only [address20,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 16384 off inside
    rw [←addr]
    exact matrixValues20 rest rows 16384 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,16384], off≠address20 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address20
        change rows * 16384 ≤ off at h
        omega
    exact (matrixFrameOriginal20 rest rows 16384 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,16384], off≠address20 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address20
        change rows * 16384 ≤ off at h
        omega
    exact (matrixFrameCandidate20 rest rows 16384 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_input1 : 131072 ≤ limits "input1") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 65536 → s.mem "vmul_7" off = t.mem "candidate_vmul_7" off) (same1 : ∀ off, off < 131072 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits original20.surfaceBody candidate20.surfaceBody written20 s t a b := by
  simpa only [widthOriginal20_exact,widthCandidate20_exact,written20] using
    pairedMatrixAt20 rest limits s t 8192 (Nat.le_refl _) cap_vmul_7 cap_input1 cap_candidate_vmul_7 cap_vmm_1 cap_candidate_vmm_1 same0 same1

#axiomsClean pairedMatrixAt20
#axiomsClean pairedStage20
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
