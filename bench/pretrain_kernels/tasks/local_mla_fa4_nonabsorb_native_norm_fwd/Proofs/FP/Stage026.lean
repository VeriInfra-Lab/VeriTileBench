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

def widthOriginal26 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r26_row = tl.arange($(rows))
    r26_col = tl.arange($(cols))
    r26_lane = tl.arange($(512))
    r26_left = tl.load($(input0_ptr) + ((((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r26_row[:, None] * $(512)) + r26_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r26_right = tl.load($(vto_copy_3_ptr) + (((r26_col[None, :] % $(320)) * $(512)) + (r26_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r26_value = tl.dot(r26_left, r26_right)
    r26_value = r26_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r26_row[:, None] * $(320)) + r26_col[None, :]), r26_value)
  }

theorem widthOriginal26_exact : widthOriginal26 256 320=original26 := rfl

def startOriginal26 (rows cols : Nat) := (widthOriginal26 rows cols).surfaceBody.take 3

def bodyOriginal26 (rows cols : Nat) := (widthOriginal26 rows cols).surfaceBody.drop 3

theorem splitOriginal26 (rows cols : Nat) :
    (widthOriginal26 rows cols).surfaceBody = startOriginal26 rows cols ++ bodyOriginal26 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal26 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r26_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r26_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r26_lane"=some (fun i=>i.1.val)

def prepareOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal26,widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal26 rows cols (prepareOriginal26 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal26,State.setReg]

theorem safePrepareOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal26 rows cols) s := by
  simp [startOriginal26,widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal26 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal26,widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal26 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤320)
    (source0 : 131072≤b "input0") (source1 : 163840≤b "vto_copy_3") (out : 81920≤b "vmm_2") :
    Safety.traceSafeList (model rest) b (bodyOriginal26 rows cols) s := by
  simp [bodyOriginal26,widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal26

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

def widthCandidate26 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r26_row = tl.arange($(rows))
    r26_col = tl.arange($(cols))
    r26_lane = tl.arange($(512))
    r26_left = tl.load($(input0_ptr) + ((((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r26_row[:, None] * $(512)) + r26_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r26_right = tl.load($(candidate_vto_copy_3_ptr) + (((r26_col[None, :] % $(320)) * $(512)) + (r26_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r26_value = tl.dot(r26_left, r26_right)
    r26_value = r26_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r26_row[:, None] * $(320)) + r26_col[None, :]), r26_value)
  }

theorem widthCandidate26_exact : widthCandidate26 256 320=candidate26 := rfl

def startCandidate26 (rows cols : Nat) := (widthCandidate26 rows cols).surfaceBody.take 3

def bodyCandidate26 (rows cols : Nat) := (widthCandidate26 rows cols).surfaceBody.drop 3

theorem splitCandidate26 (rows cols : Nat) :
    (widthCandidate26 rows cols).surfaceBody = startCandidate26 rows cols ++ bodyCandidate26 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate26 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r26_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r26_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r26_lane"=some (fun i=>i.1.val)

def prepareCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate26 rows cols (prepareCandidate26 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate26,State.setReg]

theorem safePrepareCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate26 rows cols) s := by
  simp [startCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate26 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate26 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤320)
    (source0 : 131072≤b "input0") (source1 : 163840≤b "candidate_vto_copy_3") (out : 81920≤b "candidate_vmm_2") :
    Safety.traceSafeList (model rest) b (bodyCandidate26 rows cols) s := by
  simp [bodyCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate26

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

def address26 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*320+i.2.1.val

theorem address26_injective {rows cols : Nat} (fit : cols≤320) :
    Function.Injective (@address26 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address26 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues26 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal26 rows cols s) (b : AxesCandidate26 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤320)
    (same0 : ∀ off, off<131072 → s.mem "input0" off=t.mem "input0" off) (same1 : ∀ off, off<163840 → s.mem "vto_copy_3" off=t.mem "candidate_vto_copy_3" off) (i : TileIndex [rows,cols]) :
    (workOriginal26 rest rows cols s a).val.mem "vmm_2" (address26 i) =
      (workCandidate26 rest rows cols t b).val.mem "candidate_vmm_2" (address26 i) := by
  simp only [workOriginal26,workCandidate26]
  erw [State.scatter_readback "vmm_2" (address26) _ _ i (address26_injective colsFit),
      State.scatter_readback "candidate_vmm_2" (address26) _ _ i (address26_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal26 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal26 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address26 i) :
    (workOriginal26 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal26]
  exact State.scatter_frame "vmm_2" (address26) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate26 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address26 i) :
    (workCandidate26 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate26]
  exact State.scatter_frame "candidate_vmm_2" (address26) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues26
#axiomsClean matrixFrameOriginal26
#axiomsClean matrixFrameCandidate26
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written26 : RegionPair := ⟨"vmm_2","candidate_vmm_2",81920⟩


private theorem blockAddress26 (off : Nat) (inside : off < 81920) :
    (DenseTile.matrixIndex 256 320 off inside).1.val*320+
      (DenseTile.matrixIndex 256 320 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 320 off inside

attribute [local irreducible] prepareOriginal26 prepareCandidate26 workOriginal26 workCandidate26 in
theorem pairedStage26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 131072 ≤ limits "input0") (cap_vto_copy_3 : 163840 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 163840 ≤ limits "candidate_vto_copy_3") (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (same0 : ∀ off, off < 131072 → s.mem "input0" off = t.mem "input0" off) (same1 : ∀ off, off < 163840 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits original26.surfaceBody candidate26.surfaceBody written26 s t a b := by
  let a := prepareOriginal26 rest 256 320 s
  let b := prepareCandidate26 rest 256 320 t
  have tracedA : Trace (model rest) limits (startOriginal26 256 320) s a.val :=
    ⟨a.property,safePrepareOriginal26 rest 256 320 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate26 256 320) t b.val :=
    ⟨b.property,safePrepareCandidate26 rest 256 320 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal26
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate26
    rfl
  have axesA := preparedOriginal26 rest 256 320 s
  have axesB := preparedCandidate26 rest 256 320 t
  have related0 (i : Nat) (inside : i < 131072) : a.val.mem "input0" i = b.val.mem "input0" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 163840) : a.val.mem "vto_copy_3" i = b.val.mem "candidate_vto_copy_3" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal26 rest 256 320 a.val axesA
  let d := workCandidate26 rest 256 320 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal26 256 320) a.val c.val :=
    ⟨c.property, safeWorkOriginal26 rest 256 320 a.val axesA limits (by decide) (by decide) cap_input0 cap_vto_copy_3 cap_vmm_2⟩
  have nextB : Trace (model rest) limits (bodyCandidate26 256 320) b.val d.val :=
    ⟨d.property, safeWorkCandidate26 rest 256 320 b.val axesB limits (by decide) (by decide) cap_input0 cap_candidate_vto_copy_3 cap_candidate_vmm_2⟩
  rw [←widthOriginal26_exact,←widthCandidate26_exact,splitOriginal26,splitCandidate26]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex 256 320 off inside
    have addr : address26 i=off := blockAddress26 off inside
    rw [←addr]
    exact matrixValues26 rest 256 320 a.val b.val axesA axesB (by decide) (by decide) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_2" ∨ ∀ i : TileIndex [256,320], off≠address26 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address26
        change 81920 ≤ off at h
        omega
    exact (matrixFrameOriginal26 rest 256 320 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_2" ∨ ∀ i : TileIndex [256,320], off≠address26 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address26
        change 81920 ≤ off at h
        omega
    exact (matrixFrameCandidate26 rest 256 320 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

#axiomsClean pairedStage26
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
