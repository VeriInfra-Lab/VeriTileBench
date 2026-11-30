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

def widthOriginal5 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r5_row = tl.arange($(rows))
    r5_col = tl.arange($(cols))
    r5_lane = tl.arange($(16384))
    r5_left = tl.load($(vto_copy_ptr) + ((((((r5_row[:, None] * $(16384)) + r5_lane[None, :]) / $(67108864)) % $(2)) * $(67108864)) + (((((r5_row[:, None] * $(16384)) + r5_lane[None, :]) / $(16384)) % $(4096)) * $(16384)) + (((r5_row[:, None] * $(16384)) + r5_lane[None, :]) % $(16384))), dtype=tl.float32)
    r5_right = tl.load($(input1_ptr) + (((r5_col[None, :] % $(16)) * $(16384)) + (r5_lane[:, None] % $(16384))), dtype=tl.float32)
    r5_value = tl.dot(r5_left, r5_right)
    r5_value = r5_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r5_row[:, None] * $(16)) + r5_col[None, :]), r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 8192 16=original5 := rfl

def startOriginal5 (rows cols : Nat) := (widthOriginal5 rows cols).surfaceBody.take 3

def bodyOriginal5 (rows cols : Nat) := (widthOriginal5 rows cols).surfaceBody.drop 3

theorem splitOriginal5 (rows cols : Nat) :
    (widthOriginal5 rows cols).surfaceBody = startOriginal5 rows cols ++ bodyOriginal5 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal5 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r5_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r5_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [16384] "r5_lane"=some (fun i=>i.1.val)

def prepareOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal5 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal5,widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal5 rows cols (prepareOriginal5 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal5,State.setReg]

theorem safePrepareOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal5 rows cols) s := by
  simp [startOriginal5,widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal5 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal5 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal5,widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal5 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16)
    (source0 : 134217728≤b "vto_copy") (source1 : 262144≤b "input1") (out : 131072≤b "vmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal5 rows cols) s := by
  simp [bodyOriginal5,widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal5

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

def widthCandidate5 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r5_row = tl.arange($(rows))
    r5_col = tl.arange($(cols))
    r5_lane = tl.arange($(16384))
    r5_left = tl.load($(candidate_vto_copy_ptr) + ((((((r5_row[:, None] * $(16384)) + r5_lane[None, :]) / $(67108864)) % $(2)) * $(67108864)) + (((((r5_row[:, None] * $(16384)) + r5_lane[None, :]) / $(16384)) % $(4096)) * $(16384)) + (((r5_row[:, None] * $(16384)) + r5_lane[None, :]) % $(16384))), dtype=tl.float32)
    r5_right = tl.load($(input1_ptr) + (((r5_col[None, :] % $(16)) * $(16384)) + (r5_lane[:, None] % $(16384))), dtype=tl.float32)
    r5_value = tl.dot(r5_left, r5_right)
    r5_value = r5_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r5_row[:, None] * $(16)) + r5_col[None, :]), r5_value)
  }

theorem widthCandidate5_exact : widthCandidate5 8192 16=candidate5 := rfl

def startCandidate5 (rows cols : Nat) := (widthCandidate5 rows cols).surfaceBody.take 3

def bodyCandidate5 (rows cols : Nat) := (widthCandidate5 rows cols).surfaceBody.drop 3

theorem splitCandidate5 (rows cols : Nat) :
    (widthCandidate5 rows cols).surfaceBody = startCandidate5 rows cols ++ bodyCandidate5 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate5 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r5_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r5_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [16384] "r5_lane"=some (fun i=>i.1.val)

def prepareCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate5 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate5 rows cols (prepareCandidate5 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate5,State.setReg]

theorem safePrepareCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate5 rows cols) s := by
  simp [startCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate5 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate5 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate5 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤16)
    (source0 : 134217728≤b "candidate_vto_copy") (source1 : 262144≤b "input1") (out : 131072≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate5 rows cols) s := by
  simp [bodyCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate5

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

def address5 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*16+i.2.1.val

theorem address5_injective {rows cols : Nat} (fit : cols≤16) :
    Function.Injective (@address5 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address5 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues5 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal5 rows cols s) (b : AxesCandidate5 rows cols t)
    (rowsFit : rows≤8192) (colsFit : cols≤16)
    (same0 : ∀ off, off<134217728 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (same1 : ∀ off, off<262144 → s.mem "input1" off=t.mem "input1" off) (i : TileIndex [rows,cols]) :
    (workOriginal5 rest rows cols s a).val.mem "vmm" (address5 i) =
      (workCandidate5 rest rows cols t b).val.mem "candidate_vmm" (address5 i) := by
  simp only [workOriginal5,workCandidate5]
  erw [State.scatter_readback "vmm" (address5) _ _ i (address5_injective colsFit),
      State.scatter_readback "candidate_vmm" (address5) _ _ i (address5_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal5 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal5 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address5 i) :
    (workOriginal5 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal5]
  exact State.scatter_frame "vmm" (address5) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate5 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate5 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address5 i) :
    (workCandidate5 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate5]
  exact State.scatter_frame "candidate_vmm" (address5) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues5
#axiomsClean matrixFrameOriginal5
#axiomsClean matrixFrameCandidate5
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written5 : RegionPair := ⟨"vmm","candidate_vmm",131072⟩

attribute [local irreducible] prepareOriginal5 prepareCandidate5 workOriginal5 workCandidate5 in
theorem pairedMatrixAt5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤8192) (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_input1 : 262144 ≤ limits "input1") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vmm : 131072 ≤ limits "vmm") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) (same1 : ∀ off, off < 262144 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal5 rows 16).surfaceBody (widthCandidate5 rows 16).surfaceBody
      ⟨"vmm","candidate_vmm",rows*16⟩ s t a b := by
  let a := prepareOriginal5 rest rows 16 s
  let b := prepareCandidate5 rest rows 16 t
  have tracedA : Trace (model rest) limits (startOriginal5 rows 16) s a.val :=
    ⟨a.property,safePrepareOriginal5 rest rows 16 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate5 rows 16) t b.val :=
    ⟨b.property,safePrepareCandidate5 rest rows 16 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal5; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate5; rfl
  have axesA := preparedOriginal5 rest rows 16 s
  have axesB := preparedCandidate5 rest rows 16 t
  have related0 (i : Nat) (inside : i < 134217728) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 262144) : a.val.mem "input1" i = b.val.mem "input1" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal5 rest rows 16 a.val axesA
  let d := workCandidate5 rest rows 16 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal5 rows 16) a.val c.val :=
    ⟨c.property, safeWorkOriginal5 rest rows 16 a.val axesA limits fit (Nat.le_refl _) cap_vto_copy cap_input1 cap_vmm⟩
  have nextB : Trace (model rest) limits (bodyCandidate5 rows 16) b.val d.val :=
    ⟨d.property, safeWorkCandidate5 rest rows 16 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vto_copy cap_input1 cap_candidate_vmm⟩
  rw [splitOriginal5,splitCandidate5]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 16 off inside
    have addr : address5 i=off := by
      simpa only [address5,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 16 off inside
    rw [←addr]
    exact matrixValues5 rest rows 16 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm" ∨ ∀ i : TileIndex [rows,16], off≠address5 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address5
        change rows * 16 ≤ off at h
        omega
    exact (matrixFrameOriginal5 rest rows 16 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm" ∨ ∀ i : TileIndex [rows,16], off≠address5 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address5
        change rows * 16 ≤ off at h
        omega
    exact (matrixFrameCandidate5 rest rows 16 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_input1 : 262144 ≤ limits "input1") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vmm : 131072 ≤ limits "vmm") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) (same1 : ∀ off, off < 262144 → s.mem "input1" off = t.mem "input1" off) :
    ∃ a b, StageResult (model rest) limits original5.surfaceBody candidate5.surfaceBody written5 s t a b := by
  simpa only [widthOriginal5_exact,widthCandidate5_exact,written5] using
    pairedMatrixAt5 rest limits s t 8192 (Nat.le_refl _) cap_vto_copy cap_input1 cap_candidate_vto_copy cap_vmm cap_candidate_vmm same0 same1

#axiomsClean pairedMatrixAt5
#axiomsClean pairedStage5
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
