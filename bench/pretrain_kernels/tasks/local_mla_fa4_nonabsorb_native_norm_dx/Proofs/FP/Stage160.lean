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

def widthOriginal160 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vto_copy_35_ptr : RegionName := "vto_copy_35"
  let vmm_7_ptr : RegionName := "vmm_7"
  triton {
    r160_row = tl.arange($(rows))
    r160_col = tl.arange($(cols))
    r160_lane = tl.arange($(256))
    r160_left = tl.load($(vto_copy_35_ptr) + ((((((r160_row[:, None] * $(256)) + r160_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r160_row[:, None] * $(256)) + r160_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r160_row[:, None] * $(256)) + r160_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r160_right = tl.load($(vto_copy_ptr) + (((r160_lane[:, None] % $(256)) * $(512)) + (r160_col[None, :] % $(512))), dtype=tl.bfloat16)
    r160_value = tl.dot(r160_left, r160_right)
    r160_value = r160_value.to(tl.bfloat16)
    tl.store($(vmm_7_ptr) + ((r160_row[:, None] * $(512)) + r160_col[None, :]), r160_value)
  }

theorem widthOriginal160_exact : widthOriginal160 256 512=original160 := rfl

def startOriginal160 (rows cols : Nat) := (widthOriginal160 rows cols).surfaceBody.take 3

def bodyOriginal160 (rows cols : Nat) := (widthOriginal160 rows cols).surfaceBody.drop 3

theorem splitOriginal160 (rows cols : Nat) :
    (widthOriginal160 rows cols).surfaceBody = startOriginal160 rows cols ++ bodyOriginal160 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal160 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r160_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r160_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r160_lane"=some (fun i=>i.1.val)

def prepareOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal160 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal160,widthOriginal160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal160 rows cols (prepareOriginal160 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal160,State.setReg]

theorem safePrepareOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal160 rows cols) s := by
  simp [startOriginal160,widthOriginal160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal160 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal160 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal160,widthOriginal160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal160 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 65536≤b "vto_copy_35") (source1 : 131072≤b "vto_copy") (out : 131072≤b "vmm_7") :
    Safety.traceSafeList (model rest) b (bodyOriginal160 rows cols) s := by
  simp [bodyOriginal160,widthOriginal160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal160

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

def widthCandidate160 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  triton {
    r160_row = tl.arange($(rows))
    r160_col = tl.arange($(cols))
    r160_lane = tl.arange($(256))
    r160_left = tl.load($(candidate_vto_copy_35_ptr) + ((((((r160_row[:, None] * $(256)) + r160_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r160_row[:, None] * $(256)) + r160_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r160_row[:, None] * $(256)) + r160_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r160_right = tl.load($(candidate_vto_copy_ptr) + (((r160_lane[:, None] % $(256)) * $(512)) + (r160_col[None, :] % $(512))), dtype=tl.bfloat16)
    r160_value = tl.dot(r160_left, r160_right)
    r160_value = r160_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_7_ptr) + ((r160_row[:, None] * $(512)) + r160_col[None, :]), r160_value)
  }

theorem widthCandidate160_exact : widthCandidate160 256 512=candidate160 := rfl

def startCandidate160 (rows cols : Nat) := (widthCandidate160 rows cols).surfaceBody.take 3

def bodyCandidate160 (rows cols : Nat) := (widthCandidate160 rows cols).surfaceBody.drop 3

theorem splitCandidate160 (rows cols : Nat) :
    (widthCandidate160 rows cols).surfaceBody = startCandidate160 rows cols ++ bodyCandidate160 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate160 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r160_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r160_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r160_lane"=some (fun i=>i.1.val)

def prepareCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate160 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate160,widthCandidate160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate160 rows cols (prepareCandidate160 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate160,State.setReg]

theorem safePrepareCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate160 rows cols) s := by
  simp [startCandidate160,widthCandidate160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate160 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate160 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate160,widthCandidate160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate160 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 65536≤b "candidate_vto_copy_35") (source1 : 131072≤b "candidate_vto_copy") (out : 131072≤b "candidate_vmm_7") :
    Safety.traceSafeList (model rest) b (bodyCandidate160 rows cols) s := by
  simp [bodyCandidate160,widthCandidate160,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate160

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

def address160 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*512+i.2.1.val

theorem address160_injective {rows cols : Nat} (fit : cols≤512) :
    Function.Injective (@address160 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address160 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues160 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal160 rows cols s) (b : AxesCandidate160 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤512)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_35" off=t.mem "candidate_vto_copy_35" off) (same1 : ∀ off, off<131072 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (i : TileIndex [rows,cols]) :
    (workOriginal160 rest rows cols s a).val.mem "vmm_7" (address160 i) =
      (workCandidate160 rest rows cols t b).val.mem "candidate_vmm_7" (address160 i) := by
  simp only [workOriginal160,workCandidate160]
  erw [State.scatter_readback "vmm_7" (address160) _ _ i (address160_injective colsFit),
      State.scatter_readback "candidate_vmm_7" (address160) _ _ i (address160_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal160 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal160 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_7" ∨ ∀ i : TileIndex [rows,cols], off≠address160 i) :
    (workOriginal160 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal160]
  exact State.scatter_frame "vmm_7" (address160) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate160 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate160 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_7" ∨ ∀ i : TileIndex [rows,cols], off≠address160 i) :
    (workCandidate160 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate160]
  exact State.scatter_frame "candidate_vmm_7" (address160) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues160
#axiomsClean matrixFrameOriginal160
#axiomsClean matrixFrameCandidate160
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written160 : RegionPair := ⟨"vmm_7","candidate_vmm_7",131072⟩


private theorem blockAddress160 (off : Nat) (inside : off < 131072) :
    (DenseTile.matrixIndex 256 512 off inside).1.val*512+
      (DenseTile.matrixIndex 256 512 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 512 off inside

attribute [local irreducible] prepareOriginal160 prepareCandidate160 workOriginal160 workCandidate160 in
theorem pairedStage160 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_35 : 65536 ≤ limits "vto_copy_35") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy_35 : 65536 ≤ limits "candidate_vto_copy_35") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (cap_vmm_7 : 131072 ≤ limits "vmm_7") (cap_candidate_vmm_7 : 131072 ≤ limits "candidate_vmm_7") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_35" off = t.mem "candidate_vto_copy_35" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original160.surfaceBody candidate160.surfaceBody written160 s t a b := by
  let a := prepareOriginal160 rest 256 512 s
  let b := prepareCandidate160 rest 256 512 t
  have tracedA : Trace (model rest) limits (startOriginal160 256 512) s a.val :=
    ⟨a.property,safePrepareOriginal160 rest 256 512 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate160 256 512) t b.val :=
    ⟨b.property,safePrepareCandidate160 rest 256 512 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal160
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate160
    rfl
  have axesA := preparedOriginal160 rest 256 512 s
  have axesB := preparedCandidate160 rest 256 512 t
  have related0 (i : Nat) (inside : i < 65536) : a.val.mem "vto_copy_35" i = b.val.mem "candidate_vto_copy_35" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 131072) : a.val.mem "vto_copy" i = b.val.mem "candidate_vto_copy" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal160 rest 256 512 a.val axesA
  let d := workCandidate160 rest 256 512 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal160 256 512) a.val c.val :=
    ⟨c.property, safeWorkOriginal160 rest 256 512 a.val axesA limits (by decide) (by decide) cap_vto_copy_35 cap_vto_copy cap_vmm_7⟩
  have nextB : Trace (model rest) limits (bodyCandidate160 256 512) b.val d.val :=
    ⟨d.property, safeWorkCandidate160 rest 256 512 b.val axesB limits (by decide) (by decide) cap_candidate_vto_copy_35 cap_candidate_vto_copy cap_candidate_vmm_7⟩
  rw [←widthOriginal160_exact,←widthCandidate160_exact,splitOriginal160,splitCandidate160]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex 256 512 off inside
    have addr : address160 i=off := blockAddress160 off inside
    rw [←addr]
    exact matrixValues160 rest 256 512 a.val b.val axesA axesB (by decide) (by decide) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_7" ∨ ∀ i : TileIndex [256,512], off≠address160 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address160
        change 131072 ≤ off at h
        omega
    exact (matrixFrameOriginal160 rest 256 512 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_7" ∨ ∀ i : TileIndex [256,512], off≠address160 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address160
        change 131072 ≤ off at h
        omega
    exact (matrixFrameCandidate160 rest 256 512 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

#axiomsClean pairedStage160
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
