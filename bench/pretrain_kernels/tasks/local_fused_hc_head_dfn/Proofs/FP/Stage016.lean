import bench.pretrain_kernels.tasks.local_fused_hc_head_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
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
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmul_5_ptr : RegionName := "vmul_5"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r16_row = tl.arange($(rows))
    r16_col = tl.arange($(cols))
    r16_lane = tl.arange($(8192))
    r16_left = tl.load($(vmul_5_ptr) + ((((((r16_lane[None, :] * $(4)) + r16_row[:, None]) / $(16384)) % $(2)) * $(16384)) + (((((r16_lane[None, :] * $(4)) + r16_row[:, None]) / $(4)) % $(4096)) * $(4)) + (((r16_lane[None, :] * $(4)) + r16_row[:, None]) % $(4))), dtype=tl.float32)
    r16_right = tl.load($(vto_copy_ptr) + ((((((r16_lane[:, None] * $(8192)) + r16_col[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r16_lane[:, None] * $(8192)) + r16_col[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r16_lane[:, None] * $(8192)) + r16_col[None, :]) % $(8192))), dtype=tl.float32)
    r16_value = tl.dot(r16_left, r16_right)
    r16_value = r16_value.to(tl.float32)
    tl.store($(vmm_1_ptr) + ((r16_row[:, None] * $(8192)) + r16_col[None, :]), r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 4 8192=original16 := rfl

def startOriginal16 (rows cols : Nat) := (widthOriginal16 rows cols).surfaceBody.take 3

def bodyOriginal16 (rows cols : Nat) := (widthOriginal16 rows cols).surfaceBody.drop 3

theorem splitOriginal16 (rows cols : Nat) :
    (widthOriginal16 rows cols).surfaceBody = startOriginal16 rows cols ++ bodyOriginal16 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal16 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r16_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r16_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r16_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤4) (colsFit : cols≤8192)
    (source0 : 32768≤b "vmul_5") (source1 : 67108864≤b "vto_copy") (out : 32768≤b "vmm_1") :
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
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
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
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r16_row = tl.arange($(rows))
    r16_col = tl.arange($(cols))
    r16_lane = tl.arange($(8192))
    r16_left = tl.load($(candidate_vmul_5_ptr) + ((((((r16_lane[None, :] * $(4)) + r16_row[:, None]) / $(16384)) % $(2)) * $(16384)) + (((((r16_lane[None, :] * $(4)) + r16_row[:, None]) / $(4)) % $(4096)) * $(4)) + (((r16_lane[None, :] * $(4)) + r16_row[:, None]) % $(4))), dtype=tl.float32)
    r16_right = tl.load($(candidate_vto_copy_ptr) + ((((((r16_lane[:, None] * $(8192)) + r16_col[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r16_lane[:, None] * $(8192)) + r16_col[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r16_lane[:, None] * $(8192)) + r16_col[None, :]) % $(8192))), dtype=tl.float32)
    r16_value = tl.dot(r16_left, r16_right)
    r16_value = r16_value.to(tl.float32)
    tl.store($(candidate_vmm_1_ptr) + ((r16_row[:, None] * $(8192)) + r16_col[None, :]), r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 4 8192=candidate16 := rfl

def startCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.take 3

def bodyCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.drop 3

theorem splitCandidate16 (rows cols : Nat) :
    (widthCandidate16 rows cols).surfaceBody = startCandidate16 rows cols ++ bodyCandidate16 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate16 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r16_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r16_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r16_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤4) (colsFit : cols≤8192)
    (source0 : 32768≤b "candidate_vmul_5") (source1 : 67108864≤b "candidate_vto_copy") (out : 32768≤b "candidate_vmm_1") :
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
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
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
  i.1.val*8192+i.2.1.val

theorem address16_injective {rows cols : Nat} (fit : cols≤8192) :
    Function.Injective (@address16 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address16 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues16 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal16 rows cols s) (b : AxesCandidate16 rows cols t)
    (rowsFit : rows≤4) (colsFit : cols≤8192)
    (same0 : ∀ off, off<32768 → s.mem "vmul_5" off=t.mem "candidate_vmul_5" off) (same1 : ∀ off, off<67108864 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (i : TileIndex [rows,cols]) :
    (workOriginal16 rest rows cols s a).val.mem "vmm_1" (address16 i) =
      (workCandidate16 rest rows cols t b).val.mem "candidate_vmm_1" (address16 i) := by
  simp only [workOriginal16,workCandidate16]
  erw [State.scatter_readback "vmm_1" (address16) _ _ i (address16_injective colsFit),
      State.scatter_readback "candidate_vmm_1" (address16) _ _ i (address16_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal16 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal16 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address16 i) :
    (workOriginal16 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal16]
  exact State.scatter_frame "vmm_1" (address16) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate16 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address16 i) :
    (workCandidate16 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate16]
  exact State.scatter_frame "candidate_vmm_1" (address16) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues16
#axiomsClean matrixFrameOriginal16
#axiomsClean matrixFrameCandidate16
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written16 : RegionPair := ⟨"vmm_1","candidate_vmm_1",32768⟩

attribute [local irreducible] prepareOriginal16 prepareCandidate16 workOriginal16 workCandidate16 in
theorem pairedMatrixAt16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤4) (cap_vmul_5 : 32768 ≤ limits "vmul_5") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vmul_5 : 32768 ≤ limits "candidate_vmul_5") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmm_1 : 32768 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 32768 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal16 rows 8192).surfaceBody (widthCandidate16 rows 8192).surfaceBody
      ⟨"vmm_1","candidate_vmm_1",rows*8192⟩ s t a b := by
  let a := prepareOriginal16 rest rows 8192 s
  let b := prepareCandidate16 rest rows 8192 t
  have tracedA : Trace (model rest) limits (startOriginal16 rows 8192) s a.val :=
    ⟨a.property,safePrepareOriginal16 rest rows 8192 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate16 rows 8192) t b.val :=
    ⟨b.property,safePrepareCandidate16 rest rows 8192 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal16; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate16; rfl
  have axesA := preparedOriginal16 rest rows 8192 s
  have axesB := preparedCandidate16 rest rows 8192 t
  have related0 (i : Nat) (inside : i < 32768) : a.val.mem "vmul_5" i = b.val.mem "candidate_vmul_5" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 67108864) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal16 rest rows 8192 a.val axesA
  let d := workCandidate16 rest rows 8192 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal16 rows 8192) a.val c.val :=
    ⟨c.property, safeWorkOriginal16 rest rows 8192 a.val axesA limits fit (Nat.le_refl _) cap_vmul_5 cap_vto_copy cap_vmm_1⟩
  have nextB : Trace (model rest) limits (bodyCandidate16 rows 8192) b.val d.val :=
    ⟨d.property, safeWorkCandidate16 rest rows 8192 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vmul_5 cap_candidate_vto_copy cap_candidate_vmm_1⟩
  rw [splitOriginal16,splitCandidate16]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 8192 off inside
    have addr : address16 i=off := by
      simpa only [address16,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 8192 off inside
    rw [←addr]
    exact matrixValues16 rest rows 8192 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,8192], off≠address16 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address16
        change rows * 8192 ≤ off at h
        omega
    exact (matrixFrameOriginal16 rest rows 8192 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,8192], off≠address16 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address16
        change rows * 8192 ≤ off at h
        omega
    exact (matrixFrameCandidate16 rest rows 8192 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_5 : 32768 ≤ limits "vmul_5") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vmul_5 : 32768 ≤ limits "candidate_vmul_5") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmm_1 : 32768 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 32768 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  simpa only [widthOriginal16_exact,widthCandidate16_exact,written16] using
    pairedMatrixAt16 rest limits s t 4 (Nat.le_refl _) cap_vmul_5 cap_vto_copy cap_candidate_vmul_5 cap_candidate_vto_copy cap_vmm_1 cap_candidate_vmm_1 same0 same1

#axiomsClean pairedMatrixAt16
#axiomsClean pairedStage16
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
