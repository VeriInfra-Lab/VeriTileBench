import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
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
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r25_row = tl.arange($(rows))
    r25_col = tl.arange($(cols))
    r25_lane = tl.arange($(256))
    r25_left = tl.load($(vto_copy_18_ptr) + ((((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r25_row[:, None] * $(256)) + r25_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r25_right = tl.load($(vto_copy_2_ptr) + (((r25_col[None, :] % $(1536)) * $(256)) + (r25_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r25_value = tl.dot(r25_left, r25_right)
    r25_value = r25_value.to(tl.bfloat16)
    tl.store($(vmm_1_ptr) + ((r25_row[:, None] * $(1536)) + r25_col[None, :]), r25_value)
  }

theorem widthOriginal25_exact : widthOriginal25 256 1536=original25 := rfl

def startOriginal25 (rows cols : Nat) := (widthOriginal25 rows cols).surfaceBody.take 3

def bodyOriginal25 (rows cols : Nat) := (widthOriginal25 rows cols).surfaceBody.drop 3

theorem splitOriginal25 (rows cols : Nat) :
    (widthOriginal25 rows cols).surfaceBody = startOriginal25 rows cols ++ bodyOriginal25 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal25 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r25_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r25_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r25_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1536)
    (source0 : 65536≤b "vto_copy_18") (source1 : 393216≤b "vto_copy_2") (out : 393216≤b "vmm_1") :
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
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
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
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r25_row = tl.arange($(rows))
    r25_col = tl.arange($(cols))
    r25_lane = tl.arange($(256))
    r25_left = tl.load($(candidate_vto_copy_18_ptr) + ((((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r25_row[:, None] * $(256)) + r25_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r25_right = tl.load($(candidate_vto_copy_2_ptr) + (((r25_col[None, :] % $(1536)) * $(256)) + (r25_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r25_value = tl.dot(r25_left, r25_right)
    r25_value = r25_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_1_ptr) + ((r25_row[:, None] * $(1536)) + r25_col[None, :]), r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 256 1536=candidate25 := rfl

def startCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.take 3

def bodyCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.drop 3

theorem splitCandidate25 (rows cols : Nat) :
    (widthCandidate25 rows cols).surfaceBody = startCandidate25 rows cols ++ bodyCandidate25 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate25 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r25_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r25_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r25_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1536)
    (source0 : 65536≤b "candidate_vto_copy_18") (source1 : 393216≤b "candidate_vto_copy_2") (out : 393216≤b "candidate_vmm_1") :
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
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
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
  i.1.val*1536+i.2.1.val

theorem address25_injective {rows cols : Nat} (fit : cols≤1536) :
    Function.Injective (@address25 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address25 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues25 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal25 rows cols s) (b : AxesCandidate25 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤1536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_18" off=t.mem "candidate_vto_copy_18" off) (same1 : ∀ off, off<393216 → s.mem "vto_copy_2" off=t.mem "candidate_vto_copy_2" off) (i : TileIndex [rows,cols]) :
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
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written25 : RegionPair := ⟨"vmm_1","candidate_vmm_1",393216⟩


private theorem blockAddress25 (off : Nat) (inside : off < 393216) :
    (DenseTile.matrixIndex 256 1536 off inside).1.val*1536+
      (DenseTile.matrixIndex 256 1536 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 1536 off inside

private theorem readMatrix25 (c d : State Word)
    (same : ∀ i : TileIndex [256,1536],
      c.mem "vmm_1" (address25 i) = d.mem "candidate_vmm_1" (address25 i)) :
    written25.ReadsAgree c d := by
  intro off inside
  let i := DenseTile.matrixIndex 256 1536 off inside
  have addr : address25 i = off := blockAddress25 off inside
  exact (congrArg (c.mem "vmm_1") addr).symm.trans
    ((same i).trans (congrArg (d.mem "candidate_vmm_1") addr))

private theorem preserveMatrix25 (region : RegionName) (s p u : State Word)
    (before : p.mem = s.mem)
    (kept : ∀ r off, (r ≠ region ∨ ∀ i : TileIndex [256,1536], off ≠ address25 i) →
      u.mem r off = p.mem r off) :
    ∀ r off, (r ≠ region ∨ 393216 ≤ off) → u.mem r off = s.mem r off := by
  intro r off outside
  have misses : r ≠ region ∨ ∀ i : TileIndex [256,1536], off ≠ address25 i := by
    rcases outside with different | after
    · exact Or.inl different
    · right
      intro i
      have row := i.1.isLt
      have col := i.2.1.isLt
      unfold address25
      omega
  exact (kept r off misses).trans (congrFun (congrFun before r) off)

private theorem executeMatrixBody25 (rest : Algebra Word) (limits : RegionName → Nat)
    (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal25 rows cols s) (b : AxesCandidate25 rows cols t)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1536)
    (left0 : 65536 ≤ limits "vto_copy_18") (left1 : 393216 ≤ limits "vto_copy_2")
    (right0 : 65536 ≤ limits "candidate_vto_copy_18") (right1 : 393216 ≤ limits "candidate_vto_copy_2")
    (outA : 393216 ≤ limits "vmm_1") (outB : 393216 ≤ limits "candidate_vmm_1")
    (same0 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off)
    (same1 : ∀ off, off < 393216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ c d, Trace (model rest) limits (bodyOriginal25 rows cols) s c ∧
      Trace (model rest) limits (bodyCandidate25 rows cols) t d ∧
      (∀ i : TileIndex [rows,cols], c.mem "vmm_1" (address25 i) =
        d.mem "candidate_vmm_1" (address25 i)) ∧
      (∀ (r : RegionName) off, (r ≠ "vmm_1" ∨ ∀ i : TileIndex [rows,cols], off ≠ address25 i) →
        c.mem r off = s.mem r off) ∧
      (∀ (r : RegionName) off, (r ≠ "candidate_vmm_1" ∨ ∀ i : TileIndex [rows,cols], off ≠ address25 i) →
        d.mem r off = t.mem r off) := by
  let c := workOriginal25 rest rows cols s a
  let d := workCandidate25 rest rows cols t b
  have originalTrace : Trace (model rest) limits (bodyOriginal25 rows cols) s c.val :=
    ⟨c.property, safeWorkOriginal25 rest rows cols s a limits rowsFit colsFit left0 left1 outA⟩
  have candidateTrace : Trace (model rest) limits (bodyCandidate25 rows cols) t d.val :=
    ⟨d.property, safeWorkCandidate25 rest rows cols t b limits rowsFit colsFit right0 right1 outB⟩
  exact ⟨c.val, d.val, originalTrace, candidateTrace,
    matrixValues25 rest rows cols s t a b rowsFit colsFit same0 same1,
    matrixFrameOriginal25 rest rows cols s a, matrixFrameCandidate25 rest rows cols t b⟩

attribute [local irreducible] prepareOriginal25 prepareCandidate25 workOriginal25 workCandidate25 in
theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_vto_copy_2 : 393216 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_candidate_vto_copy_2 : 393216 ≤ limits "candidate_vto_copy_2") (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off) (same1 : ∀ off, off < 393216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  let a := prepareOriginal25 rest 256 1536 s
  let b := prepareCandidate25 rest 256 1536 t
  have tracedA : Trace (model rest) limits (startOriginal25 256 1536) s a.val :=
    ⟨a.property,safePrepareOriginal25 rest 256 1536 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate25 256 1536) t b.val :=
    ⟨b.property,safePrepareCandidate25 rest 256 1536 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal25
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate25
    rfl
  have axesA := preparedOriginal25 rest 256 1536 s
  have axesB := preparedCandidate25 rest 256 1536 t
  have related0 (i : Nat) (inside : i < 65536) : a.val.mem "vto_copy_18" i = b.val.mem "candidate_vto_copy_18" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 393216) : a.val.mem "vto_copy_2" i = b.val.mem "candidate_vto_copy_2" i := by
    rw [ma,mb]
    exact same1 i inside
  obtain ⟨c,d,nextA,nextB,cellWords,frameA,frameB⟩ :=
    executeMatrixBody25 rest limits 256 1536 a.val b.val axesA axesB (by decide) (by decide)
      cap_vto_copy_18 cap_vto_copy_2 cap_candidate_vto_copy_18 cap_candidate_vto_copy_2
      cap_vmm_1 cap_candidate_vmm_1 related0 related1
  have originalTrace : Trace (model rest) limits original25.surfaceBody s c := by
    rw [← widthOriginal25_exact, splitOriginal25]
    exact tracedA.concat nextA
  have candidateTrace : Trace (model rest) limits candidate25.surfaceBody t d := by
    rw [← widthCandidate25_exact, splitCandidate25]
    exact tracedB.concat nextB
  exact ⟨c,d,originalTrace,candidateTrace,readMatrix25 c d cellWords,
    preserveMatrix25 "vmm_1" s a.val c ma frameA,
    preserveMatrix25 "candidate_vmm_1" t b.val d mb frameB⟩

#axiomsClean readMatrix25
#axiomsClean preserveMatrix25
#axiomsClean executeMatrixBody25
#axiomsClean pairedStage25
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
