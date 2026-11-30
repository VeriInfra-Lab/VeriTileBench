import bench.pretrain_kernels.tasks.local_fused_hc_head_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal6 (rows cols : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r6_row = tl.arange($(rows))
    r6_col = tl.arange($(cols))
    r6_lane = tl.arange($(8192))
    r6_left = tl.load($(vto_copy_ptr) + ((((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r6_row[:, None] * $(8192)) + r6_lane[None, :]) % $(8192))), dtype=tl.float32)
    r6_right = tl.load($(vmul_ptr) + (((r6_col[None, :] % $(4)) * $(8192)) + (r6_lane[:, None] % $(8192))), dtype=tl.float32)
    r6_value = tl.dot(r6_left, r6_right)
    r6_value = r6_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r6_row[:, None] * $(4)) + r6_col[None, :]), r6_value)
  }

theorem widthOriginal6_exact : widthOriginal6 8192 4=original6 := rfl

def startOriginal6 (rows cols : Nat) := (widthOriginal6 rows cols).surfaceBody.take 3

def bodyOriginal6 (rows cols : Nat) := (widthOriginal6 rows cols).surfaceBody.drop 3

theorem splitOriginal6 (rows cols : Nat) :
    (widthOriginal6 rows cols).surfaceBody = startOriginal6 rows cols ++ bodyOriginal6 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal6 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r6_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r6_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r6_lane"=some (fun i=>i.1.val)

def prepareOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal6 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal6,widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal6 rows cols (prepareOriginal6 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal6,State.setReg]

theorem safePrepareOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal6 rows cols) s := by
  simp [startOriginal6,widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal6 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal6 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal6,widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal6 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤4)
    (source0 : 67108864≤b "vto_copy") (source1 : 32768≤b "vmul") (out : 32768≤b "vmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal6 rows cols) s := by
  simp [bodyOriginal6,widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal6

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate6 (rows cols : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r6_row = tl.arange($(rows))
    r6_col = tl.arange($(cols))
    r6_lane = tl.arange($(8192))
    r6_left = tl.load($(candidate_vto_copy_ptr) + ((((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r6_row[:, None] * $(8192)) + r6_lane[None, :]) % $(8192))), dtype=tl.float32)
    r6_right = tl.load($(candidate_vmul_ptr) + (((r6_col[None, :] % $(4)) * $(8192)) + (r6_lane[:, None] % $(8192))), dtype=tl.float32)
    r6_value = tl.dot(r6_left, r6_right)
    r6_value = r6_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r6_row[:, None] * $(4)) + r6_col[None, :]), r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 8192 4=candidate6 := rfl

def startCandidate6 (rows cols : Nat) := (widthCandidate6 rows cols).surfaceBody.take 3

def bodyCandidate6 (rows cols : Nat) := (widthCandidate6 rows cols).surfaceBody.drop 3

theorem splitCandidate6 (rows cols : Nat) :
    (widthCandidate6 rows cols).surfaceBody = startCandidate6 rows cols ++ bodyCandidate6 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate6 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r6_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r6_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r6_lane"=some (fun i=>i.1.val)

def prepareCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate6 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate6,widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate6 rows cols (prepareCandidate6 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate6,State.setReg]

theorem safePrepareCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate6 rows cols) s := by
  simp [startCandidate6,widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate6 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate6 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate6,widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate6 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8192) (colsFit : cols≤4)
    (source0 : 67108864≤b "candidate_vto_copy") (source1 : 32768≤b "candidate_vmul") (out : 32768≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate6 rows cols) s := by
  simp [bodyCandidate6,widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate6

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address6 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*4+i.2.1.val

theorem address6_injective {rows cols : Nat} (fit : cols≤4) :
    Function.Injective (@address6 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address6 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues6 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal6 rows cols s) (b : AxesCandidate6 rows cols t)
    (rowsFit : rows≤8192) (colsFit : cols≤4)
    (same0 : ∀ off, off<67108864 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (same1 : ∀ off, off<32768 → s.mem "vmul" off=t.mem "candidate_vmul" off) (i : TileIndex [rows,cols]) :
    (workOriginal6 rest rows cols s a).val.mem "vmm" (address6 i) =
      (workCandidate6 rest rows cols t b).val.mem "candidate_vmm" (address6 i) := by
  simp only [workOriginal6,workCandidate6]
  erw [State.scatter_readback "vmm" (address6) _ _ i (address6_injective colsFit),
      State.scatter_readback "candidate_vmm" (address6) _ _ i (address6_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal6 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal6 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address6 i) :
    (workOriginal6 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal6]
  exact State.scatter_frame "vmm" (address6) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate6 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate6 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm" ∨ ∀ i : TileIndex [rows,cols], off≠address6 i) :
    (workCandidate6 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate6]
  exact State.scatter_frame "candidate_vmm" (address6) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues6
#axiomsClean matrixFrameOriginal6
#axiomsClean matrixFrameCandidate6
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written6 : RegionPair := ⟨"vmm","candidate_vmm",32768⟩

attribute [local irreducible] prepareOriginal6 prepareCandidate6 workOriginal6 workCandidate6 in
theorem pairedMatrixAt6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤8192) (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_vmul : 32768 ≤ limits "vmul") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_candidate_vmul : 32768 ≤ limits "candidate_vmul") (cap_vmm : 32768 ≤ limits "vmm") (cap_candidate_vmm : 32768 ≤ limits "candidate_vmm") (same0 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) (same1 : ∀ off, off < 32768 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal6 rows 4).surfaceBody (widthCandidate6 rows 4).surfaceBody
      ⟨"vmm","candidate_vmm",rows*4⟩ s t a b := by
  let a := prepareOriginal6 rest rows 4 s
  let b := prepareCandidate6 rest rows 4 t
  have tracedA : Trace (model rest) limits (startOriginal6 rows 4) s a.val :=
    ⟨a.property,safePrepareOriginal6 rest rows 4 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate6 rows 4) t b.val :=
    ⟨b.property,safePrepareCandidate6 rest rows 4 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal6; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate6; rfl
  have axesA := preparedOriginal6 rest rows 4 s
  have axesB := preparedCandidate6 rest rows 4 t
  have related0 (i : Nat) (inside : i < 67108864) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 32768) : a.val.mem "vmul" i = b.val.mem "candidate_vmul" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal6 rest rows 4 a.val axesA
  let d := workCandidate6 rest rows 4 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal6 rows 4) a.val c.val :=
    ⟨c.property, safeWorkOriginal6 rest rows 4 a.val axesA limits fit (Nat.le_refl _) cap_vto_copy cap_vmul cap_vmm⟩
  have nextB : Trace (model rest) limits (bodyCandidate6 rows 4) b.val d.val :=
    ⟨d.property, safeWorkCandidate6 rest rows 4 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vto_copy cap_candidate_vmul cap_candidate_vmm⟩
  rw [splitOriginal6,splitCandidate6]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 4 off inside
    have addr : address6 i=off := by
      simpa only [address6,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 4 off inside
    rw [←addr]
    exact matrixValues6 rest rows 4 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm" ∨ ∀ i : TileIndex [rows,4], off≠address6 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address6
        change rows * 4 ≤ off at h
        omega
    exact (matrixFrameOriginal6 rest rows 4 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm" ∨ ∀ i : TileIndex [rows,4], off≠address6 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address6
        change rows * 4 ≤ off at h
        omega
    exact (matrixFrameCandidate6 rest rows 4 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_vmul : 32768 ≤ limits "vmul") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_candidate_vmul : 32768 ≤ limits "candidate_vmul") (cap_vmm : 32768 ≤ limits "vmm") (cap_candidate_vmm : 32768 ≤ limits "candidate_vmm") (same0 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) (same1 : ∀ off, off < 32768 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits original6.surfaceBody candidate6.surfaceBody written6 s t a b := by
  simpa only [widthOriginal6_exact,widthCandidate6_exact,written6] using
    pairedMatrixAt6 rest limits s t 8192 (Nat.le_refl _) cap_vto_copy cap_vmul cap_candidate_vto_copy cap_candidate_vmul cap_vmm cap_candidate_vmm same0 same1

#axiomsClean pairedMatrixAt6
#axiomsClean pairedStage6
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
