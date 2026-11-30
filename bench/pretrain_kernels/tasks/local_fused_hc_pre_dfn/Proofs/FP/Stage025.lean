import bench.pretrain_kernels.tasks.local_fused_hc_pre_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal25 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmul_9_ptr : RegionName := "vmul_9"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r25_row = tl.arange($(rows))
    r25_col = tl.arange($(cols))
    r25_lane = tl.arange($(8192))
    r25_left = tl.load($(vmul_9_ptr) + ((((((r25_lane[None, :] * $(8)) + r25_row[:, None]) / $(32768)) % $(2)) * $(32768)) + (((((r25_lane[None, :] * $(8)) + r25_row[:, None]) / $(8)) % $(4096)) * $(8)) + (((r25_lane[None, :] * $(8)) + r25_row[:, None]) % $(8))), dtype=tl.float32)
    r25_right = tl.load($(vto_copy_ptr) + ((((((r25_lane[:, None] * $(8192)) + r25_col[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r25_lane[:, None] * $(8192)) + r25_col[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r25_lane[:, None] * $(8192)) + r25_col[None, :]) % $(8192))), dtype=tl.float32)
    r25_value = tl.dot(r25_left, r25_right)
    r25_value = r25_value.to(tl.float32)
    tl.store($(vmm_1_ptr) + ((r25_row[:, None] * $(8192)) + r25_col[None, :]), r25_value)
  }

theorem widthOriginal25_exact : widthOriginal25 8 8192=original25 := rfl

def startOriginal25 (rows cols : Nat) := (widthOriginal25 rows cols).surfaceBody.take 3

def bodyOriginal25 (rows cols : Nat) := (widthOriginal25 rows cols).surfaceBody.drop 3

theorem splitOriginal25 (rows cols : Nat) :
    (widthOriginal25 rows cols).surfaceBody = startOriginal25 rows cols ++ bodyOriginal25 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal25 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r25_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r25_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r25_lane"=some (fun i=>i.1.val)

def prepareOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal25,widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal25 rows cols (prepareOriginal25 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal25,State.setReg]

theorem safePrepareOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal25 rows cols) s := by
  simp [startOriginal25,widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal25 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal25,widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal25 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8) (colsFit : cols≤8192)
    (source0 : 65536≤b "vmul_9") (source1 : 67108864≤b "vto_copy") (out : 65536≤b "vmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal25 rows cols) s := by
  simp [bodyOriginal25,widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal25

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate25 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r25_row = tl.arange($(rows))
    r25_col = tl.arange($(cols))
    r25_lane = tl.arange($(8192))
    r25_left = tl.load($(candidate_vmul_9_ptr) + ((((((r25_lane[None, :] * $(8)) + r25_row[:, None]) / $(32768)) % $(2)) * $(32768)) + (((((r25_lane[None, :] * $(8)) + r25_row[:, None]) / $(8)) % $(4096)) * $(8)) + (((r25_lane[None, :] * $(8)) + r25_row[:, None]) % $(8))), dtype=tl.float32)
    r25_right = tl.load($(candidate_vto_copy_ptr) + ((((((r25_lane[:, None] * $(8192)) + r25_col[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r25_lane[:, None] * $(8192)) + r25_col[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r25_lane[:, None] * $(8192)) + r25_col[None, :]) % $(8192))), dtype=tl.float32)
    r25_value = tl.dot(r25_left, r25_right)
    r25_value = r25_value.to(tl.float32)
    tl.store($(candidate_vmm_1_ptr) + ((r25_row[:, None] * $(8192)) + r25_col[None, :]), r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 8 8192=candidate25 := rfl

def startCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.take 3

def bodyCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.drop 3

theorem splitCandidate25 (rows cols : Nat) :
    (widthCandidate25 rows cols).surfaceBody = startCandidate25 rows cols ++ bodyCandidate25 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate25 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r25_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r25_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [8192] "r25_lane"=some (fun i=>i.1.val)

def prepareCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate25 rows cols (prepareCandidate25 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate25,State.setReg]

theorem safePrepareCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate25 rows cols) s := by
  simp [startCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate25 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate25 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8) (colsFit : cols≤8192)
    (source0 : 65536≤b "candidate_vmul_9") (source1 : 67108864≤b "candidate_vto_copy") (out : 65536≤b "candidate_vmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate25 rows cols) s := by
  simp [bodyCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate25

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address25 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*8192+i.2.1.val

theorem address25_injective {rows cols : Nat} (fit : cols≤8192) :
    Function.Injective (@address25 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address25 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues25 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal25 rows cols s) (b : AxesCandidate25 rows cols t)
    (rowsFit : rows≤8) (colsFit : cols≤8192)
    (same0 : ∀ off, off<65536 → s.mem "vmul_9" off=t.mem "candidate_vmul_9" off) (same1 : ∀ off, off<67108864 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (i : TileIndex [rows,cols]) :
    (workOriginal25 rest rows cols s a).val.mem "vmm_1" (address25 i) =
      (workCandidate25 rest rows cols t b).val.mem "candidate_vmm_1" (address25 i) := by
  simp only [workOriginal25,workCandidate25]
  erw [State.scatter_readback "vmm_1" (address25) _ _ i (address25_injective colsFit),
      State.scatter_readback "candidate_vmm_1" (address25) _ _ i (address25_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal25 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal25 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address25 i) :
    (workOriginal25 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal25]
  exact State.scatter_frame "vmm_1" (address25) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate25 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,cols], off≠address25 i) :
    (workCandidate25 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate25]
  exact State.scatter_frame "candidate_vmm_1" (address25) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues25
#axiomsClean matrixFrameOriginal25
#axiomsClean matrixFrameCandidate25
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def written25 : RegionPair := ⟨"vmm_1","candidate_vmm_1",65536⟩

attribute [local irreducible] prepareOriginal25 prepareCandidate25 workOriginal25 workCandidate25 in
theorem pairedMatrixAt25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows≤8) (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmm_1 : 65536 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 65536 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal25 rows 8192).surfaceBody (widthCandidate25 rows 8192).surfaceBody
      ⟨"vmm_1","candidate_vmm_1",rows*8192⟩ s t a b := by
  let a := prepareOriginal25 rest rows 8192 s
  let b := prepareCandidate25 rest rows 8192 t
  have tracedA : Trace (model rest) limits (startOriginal25 rows 8192) s a.val :=
    ⟨a.property,safePrepareOriginal25 rest rows 8192 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate25 rows 8192) t b.val :=
    ⟨b.property,safePrepareCandidate25 rest rows 8192 t limits⟩
  have ma : a.val.mem=s.mem := by unfold a prepareOriginal25; rfl
  have mb : b.val.mem=t.mem := by unfold b prepareCandidate25; rfl
  have axesA := preparedOriginal25 rest rows 8192 s
  have axesB := preparedCandidate25 rest rows 8192 t
  have related0 (i : Nat) (inside : i < 65536) : a.val.mem "vmul_9" i = b.val.mem "candidate_vmul_9" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 67108864) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal25 rest rows 8192 a.val axesA
  let d := workCandidate25 rest rows 8192 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal25 rows 8192) a.val c.val :=
    ⟨c.property, safeWorkOriginal25 rest rows 8192 a.val axesA limits fit (Nat.le_refl _) cap_vmul_9 cap_vto_copy cap_vmm_1⟩
  have nextB : Trace (model rest) limits (bodyCandidate25 rows 8192) b.val d.val :=
    ⟨d.property, safeWorkCandidate25 rest rows 8192 b.val axesB limits fit (Nat.le_refl _) cap_candidate_vmul_9 cap_candidate_vto_copy cap_candidate_vmm_1⟩
  rw [splitOriginal25,splitCandidate25]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex rows 8192 off inside
    have addr : address25 i=off := by
      simpa only [address25,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
        DenseTile.matrixIndex_offset rows 8192 off inside
    rw [←addr]
    exact matrixValues25 rest rows 8192 a.val b.val axesA axesB fit (Nat.le_refl _) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_1" ∨ ∀ i : TileIndex [rows,8192], off≠address25 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address25
        change rows * 8192 ≤ off at h
        omega
    exact (matrixFrameOriginal25 rest rows 8192 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_1" ∨ ∀ i : TileIndex [rows,8192], off≠address25 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address25
        change rows * 8192 ≤ off at h
        omega
    exact (matrixFrameCandidate25 rest rows 8192 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmm_1 : 65536 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 65536 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  simpa only [widthOriginal25_exact,widthCandidate25_exact,written25] using
    pairedMatrixAt25 rest limits s t 8 (Nat.le_refl _) cap_vmul_9 cap_vto_copy cap_candidate_vmul_9 cap_candidate_vto_copy cap_vmm_1 cap_candidate_vmm_1 same0 same1

#axiomsClean pairedMatrixAt25
#axiomsClean pairedStage25
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
