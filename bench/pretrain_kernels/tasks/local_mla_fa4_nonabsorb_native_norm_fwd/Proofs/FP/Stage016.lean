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

def widthOriginal16 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r16_row = tl.arange($(rows))
    r16_col = tl.arange($(cols))
    r16_lane = tl.arange($(512))
    r16_left = tl.load($(input0_ptr) + ((((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r16_row[:, None] * $(512)) + r16_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r16_right = tl.load($(vto_copy_ptr) + (((r16_col[None, :] % $(256)) * $(512)) + (r16_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r16_value = tl.dot(r16_left, r16_right)
    r16_value = r16_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r16_row[:, None] * $(256)) + r16_col[None, :]), r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 256 256=original16 := rfl

def startOriginal16 (rows cols : Nat) := (widthOriginal16 rows cols).surfaceBody.take 3

def bodyOriginal16 (rows cols : Nat) := (widthOriginal16 rows cols).surfaceBody.drop 3

theorem splitOriginal16 (rows cols : Nat) :
    (widthOriginal16 rows cols).surfaceBody = startOriginal16 rows cols ++ bodyOriginal16 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal16 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r16_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r16_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r16_lane"=some (fun i=>i.1.val)

def prepareOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal16,widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal16 rows cols (prepareOriginal16 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal16,State.setReg]

theorem safePrepareOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal16 rows cols) s := by
  simp [startOriginal16,widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal16 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal16,widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal16 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal16 rows cols) s := by
  simp [bodyOriginal16,widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal16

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

def widthCandidate16 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r16_row = tl.arange($(rows))
    r16_col = tl.arange($(cols))
    r16_lane = tl.arange($(512))
    r16_left = tl.load($(input0_ptr) + ((((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r16_row[:, None] * $(512)) + r16_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r16_right = tl.load($(candidate_vto_copy_ptr) + (((r16_col[None, :] % $(256)) * $(512)) + (r16_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r16_value = tl.dot(r16_left, r16_right)
    r16_value = r16_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_ptr) + ((r16_row[:, None] * $(256)) + r16_col[None, :]), r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 256 256=candidate16 := rfl

def startCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.take 3

def bodyCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.drop 3

theorem splitCandidate16 (rows cols : Nat) :
    (widthCandidate16 rows cols).surfaceBody = startCandidate16 rows cols ++ bodyCandidate16 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate16 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r16_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r16_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r16_lane"=some (fun i=>i.1.val)

def prepareCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate16 rows cols (prepareCandidate16 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate16,State.setReg]

theorem safePrepareCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate16 rows cols) s := by
  simp [startCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate16 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate16 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "candidate_vto_copy") (out : 65536≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate16 rows cols) s := by
  simp [bodyCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate16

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

def address16 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*256+i.2.1.val

theorem address16_injective {rows cols : Nat} (fit : cols≤256) :
    Function.Injective (@address16 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address16 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues16 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal16 rows cols s) (b : AxesCandidate16 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤256)
    (same0 : ∀ off, off<131072 → s.mem "input0" off=t.mem "input0" off) (same1 : ∀ off, off<131072 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (i : TileIndex [rows,cols]) :
    (workOriginal16 rest rows cols s a).val.mem "vmm" (address16 i) =
      (workCandidate16 rest rows cols t b).val.mem "candidate_vmm" (address16 i) := by
  simp only [workOriginal16,workCandidate16]
  erw [State.scatter_readback "vmm" (address16) _ _ i (address16_injective colsFit),
      State.scatter_readback "candidate_vmm" (address16) _ _ i (address16_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal16 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address16 i) :
    (workOriginal16 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal16]
  exact State.scatter_frame "vmm" (address16) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate16 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address16 i) :
    (workCandidate16 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate16]
  exact State.scatter_frame "candidate_vmm" (address16) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues16
#axiomsClean matrixFrameOriginal16
#axiomsClean matrixFrameCandidate16
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written16 : RegionPair := ⟨"vmm","candidate_vmm",65536⟩


private theorem blockAddress16 (off : Nat) (inside : off < 65536) :
    (DenseTile.matrixIndex 256 256 off inside).1.val*256+
      (DenseTile.matrixIndex 256 256 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 256 off inside

attribute [local irreducible] prepareOriginal16 prepareCandidate16 workOriginal16 workCandidate16 in
theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 131072 ≤ limits "input0") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (cap_vmm : 65536 ≤ limits "vmm") (cap_candidate_vmm : 65536 ≤ limits "candidate_vmm") (same0 : ∀ off, off < 131072 → s.mem "input0" off = t.mem "input0" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  let a := prepareOriginal16 rest 256 256 s
  let b := prepareCandidate16 rest 256 256 t
  have tracedA : Trace (model rest) limits (startOriginal16 256 256) s a.val :=
    ⟨a.property,safePrepareOriginal16 rest 256 256 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate16 256 256) t b.val :=
    ⟨b.property,safePrepareCandidate16 rest 256 256 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal16
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate16
    rfl
  have axesA := preparedOriginal16 rest 256 256 s
  have axesB := preparedCandidate16 rest 256 256 t
  have related0 (i : Nat) (inside : i < 131072) : a.val.mem "input0" i = b.val.mem "input0" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 131072) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal16 rest 256 256 a.val axesA
  let d := workCandidate16 rest 256 256 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal16 256 256) a.val c.val :=
    ⟨c.property, safeWorkOriginal16 rest 256 256 a.val axesA limits (by decide) (by decide) cap_input0 cap_vto_copy cap_vmm⟩
  have nextB : Trace (model rest) limits (bodyCandidate16 256 256) b.val d.val :=
    ⟨d.property, safeWorkCandidate16 rest 256 256 b.val axesB limits (by decide) (by decide) cap_input0 cap_candidate_vto_copy cap_candidate_vmm⟩
  rw [←widthOriginal16_exact,←widthCandidate16_exact,splitOriginal16,splitCandidate16]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex 256 256 off inside
    have addr : address16 i=off := blockAddress16 off inside
    rw [←addr]
    exact matrixValues16 rest 256 256 a.val b.val axesA axesB (by decide) (by decide) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm" ∨ ∀ i : TileIndex [256,256], off≠address16 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address16
        change 65536 ≤ off at h
        omega
    exact (matrixFrameOriginal16 rest 256 256 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm" ∨ ∀ i : TileIndex [256,256], off≠address16 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address16
        change 65536 ≤ off at h
        omega
    exact (matrixFrameCandidate16 rest 256 256 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

#axiomsClean pairedStage16
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
