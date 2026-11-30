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

def widthOriginal73 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vmm_4_ptr : RegionName := "vmm_4"
  triton {
    r73_row = tl.arange($(rows))
    r73_col = tl.arange($(cols))
    r73_lane = tl.arange($(512))
    r73_left = tl.load($(input1_ptr) + ((((((r73_row[:, None] * $(512)) + r73_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r73_row[:, None] * $(512)) + r73_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r73_row[:, None] * $(512)) + r73_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r73_right = tl.load($(vto_copy_6_ptr) + (((r73_lane[:, None] % $(512)) * $(1024)) + (r73_col[None, :] % $(1024))), dtype=tl.bfloat16)
    r73_value = tl.dot(r73_left, r73_right)
    r73_value = r73_value.to(tl.bfloat16)
    tl.store($(vmm_4_ptr) + ((r73_row[:, None] * $(1024)) + r73_col[None, :]), r73_value)
  }

theorem widthOriginal73_exact : widthOriginal73 256 1024=original73 := rfl

def startOriginal73 (rows cols : Nat) := (widthOriginal73 rows cols).surfaceBody.take 3

def bodyOriginal73 (rows cols : Nat) := (widthOriginal73 rows cols).surfaceBody.drop 3

theorem splitOriginal73 (rows cols : Nat) :
    (widthOriginal73 rows cols).surfaceBody = startOriginal73 rows cols ++ bodyOriginal73 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal73 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r73_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r73_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r73_lane"=some (fun i=>i.1.val)

def prepareOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal73 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal73,widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal73 rows cols (prepareOriginal73 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal73,State.setReg]

theorem safePrepareOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal73 rows cols) s := by
  simp [startOriginal73,widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal73 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal73 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal73,widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal73 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024)
    (source0 : 131072≤b "input1") (source1 : 524288≤b "vto_copy_6") (out : 262144≤b "vmm_4") :
    Safety.traceSafeList (model rest) b (bodyOriginal73 rows cols) s := by
  simp [bodyOriginal73,widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal73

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

def widthCandidate73 (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r73_row = tl.arange($(rows))
    r73_col = tl.arange($(cols))
    r73_lane = tl.arange($(512))
    r73_left = tl.load($(input1_ptr) + ((((((r73_row[:, None] * $(512)) + r73_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r73_row[:, None] * $(512)) + r73_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r73_row[:, None] * $(512)) + r73_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r73_right = tl.load($(candidate_vto_copy_6_ptr) + (((r73_lane[:, None] % $(512)) * $(1024)) + (r73_col[None, :] % $(1024))), dtype=tl.bfloat16)
    r73_value = tl.dot(r73_left, r73_right)
    r73_value = r73_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r73_row[:, None] * $(1024)) + r73_col[None, :]), r73_value)
  }

theorem widthCandidate73_exact : widthCandidate73 256 1024=candidate73 := rfl

def startCandidate73 (rows cols : Nat) := (widthCandidate73 rows cols).surfaceBody.take 3

def bodyCandidate73 (rows cols : Nat) := (widthCandidate73 rows cols).surfaceBody.drop 3

theorem splitCandidate73 (rows cols : Nat) :
    (widthCandidate73 rows cols).surfaceBody = startCandidate73 rows cols ++ bodyCandidate73 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate73 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r73_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r73_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r73_lane"=some (fun i=>i.1.val)

def prepareCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate73 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate73,widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate73 rows cols (prepareCandidate73 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate73,State.setReg]

theorem safePrepareCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate73 rows cols) s := by
  simp [startCandidate73,widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate73 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate73 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate73,widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate73 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024)
    (source0 : 131072≤b "input1") (source1 : 524288≤b "candidate_vto_copy_6") (out : 262144≤b "candidate_vmm_4") :
    Safety.traceSafeList (model rest) b (bodyCandidate73 rows cols) s := by
  simp [bodyCandidate73,widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate73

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

def address73 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*1024+i.2.1.val

theorem address73_injective {rows cols : Nat} (fit : cols≤1024) :
    Function.Injective (@address73 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address73 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues73 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal73 rows cols s) (b : AxesCandidate73 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤1024)
    (same0 : ∀ off, off<131072 → s.mem "input1" off=t.mem "input1" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_6" off=t.mem "candidate_vto_copy_6" off) (i : TileIndex [rows,cols]) :
    (workOriginal73 rest rows cols s a).val.mem "vmm_4" (address73 i) =
      (workCandidate73 rest rows cols t b).val.mem "candidate_vmm_4" (address73 i) := by
  simp only [workOriginal73,workCandidate73]
  erw [State.scatter_readback "vmm_4" (address73) _ _ i (address73_injective colsFit),
      State.scatter_readback "candidate_vmm_4" (address73) _ _ i (address73_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal73 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal73 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address73 i) :
    (workOriginal73 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal73]
  exact State.scatter_frame "vmm_4" (address73) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate73 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate73 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠address73 i) :
    (workCandidate73 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate73]
  exact State.scatter_frame "candidate_vmm_4" (address73) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues73
#axiomsClean matrixFrameOriginal73
#axiomsClean matrixFrameCandidate73
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written73 : RegionPair := ⟨"vmm_4","candidate_vmm_4",262144⟩


private theorem blockAddress73 (off : Nat) (inside : off < 262144) :
    (DenseTile.matrixIndex 256 1024 off inside).1.val*1024+
      (DenseTile.matrixIndex 256 1024 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 1024 off inside

private theorem readMatrix73 (c d : State Word)
    (same : ∀ i : TileIndex [256,1024],
      c.mem "vmm_4" (address73 i) = d.mem "candidate_vmm_4" (address73 i)) :
    written73.ReadsAgree c d := by
  intro off inside
  let i := DenseTile.matrixIndex 256 1024 off inside
  have addr : address73 i = off := blockAddress73 off inside
  exact (congrArg (c.mem "vmm_4") addr).symm.trans
    ((same i).trans (congrArg (d.mem "candidate_vmm_4") addr))

private theorem preserveMatrix73 (region : RegionName) (s p u : State Word)
    (before : p.mem = s.mem)
    (kept : ∀ r off, (r ≠ region ∨ ∀ i : TileIndex [256,1024], off ≠ address73 i) →
      u.mem r off = p.mem r off) :
    ∀ r off, (r ≠ region ∨ 262144 ≤ off) → u.mem r off = s.mem r off := by
  intro r off outside
  have misses : r ≠ region ∨ ∀ i : TileIndex [256,1024], off ≠ address73 i := by
    rcases outside with different | after
    · exact Or.inl different
    · right
      intro i
      have row := i.1.isLt
      have col := i.2.1.isLt
      unfold address73
      omega
  exact (kept r off misses).trans (congrFun (congrFun before r) off)

private theorem executeMatrixBody73 (rest : Algebra Word) (limits : RegionName → Nat)
    (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal73 rows cols s) (b : AxesCandidate73 rows cols t)
    (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (left0 : 131072 ≤ limits "input1") (left1 : 524288 ≤ limits "vto_copy_6")
    (right0 : 131072 ≤ limits "input1") (right1 : 524288 ≤ limits "candidate_vto_copy_6")
    (outA : 262144 ≤ limits "vmm_4") (outB : 262144 ≤ limits "candidate_vmm_4")
    (same0 : ∀ off, off < 131072 → s.mem "input1" off = t.mem "input1" off)
    (same1 : ∀ off, off < 524288 → s.mem "vto_copy_6" off = t.mem "candidate_vto_copy_6" off) :
    ∃ c d, Trace (model rest) limits (bodyOriginal73 rows cols) s c ∧
      Trace (model rest) limits (bodyCandidate73 rows cols) t d ∧
      (∀ i : TileIndex [rows,cols], c.mem "vmm_4" (address73 i) =
        d.mem "candidate_vmm_4" (address73 i)) ∧
      (∀ (r : RegionName) off, (r ≠ "vmm_4" ∨ ∀ i : TileIndex [rows,cols], off ≠ address73 i) →
        c.mem r off = s.mem r off) ∧
      (∀ (r : RegionName) off, (r ≠ "candidate_vmm_4" ∨ ∀ i : TileIndex [rows,cols], off ≠ address73 i) →
        d.mem r off = t.mem r off) := by
  let c := workOriginal73 rest rows cols s a
  let d := workCandidate73 rest rows cols t b
  have originalTrace : Trace (model rest) limits (bodyOriginal73 rows cols) s c.val :=
    ⟨c.property, safeWorkOriginal73 rest rows cols s a limits rowsFit colsFit left0 left1 outA⟩
  have candidateTrace : Trace (model rest) limits (bodyCandidate73 rows cols) t d.val :=
    ⟨d.property, safeWorkCandidate73 rest rows cols t b limits rowsFit colsFit right0 right1 outB⟩
  exact ⟨c.val, d.val, originalTrace, candidateTrace,
    matrixValues73 rest rows cols s t a b rowsFit colsFit same0 same1,
    matrixFrameOriginal73 rest rows cols s a, matrixFrameCandidate73 rest rows cols t b⟩

attribute [local irreducible] prepareOriginal73 prepareCandidate73 workOriginal73 workCandidate73 in
theorem pairedStage73 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input1 : 131072 ≤ limits "input1") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (same0 : ∀ off, off < 131072 → s.mem "input1" off = t.mem "input1" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_6" off = t.mem "candidate_vto_copy_6" off) :
    ∃ a b, StageResult (model rest) limits original73.surfaceBody candidate73.surfaceBody written73 s t a b := by
  let a := prepareOriginal73 rest 256 1024 s
  let b := prepareCandidate73 rest 256 1024 t
  have tracedA : Trace (model rest) limits (startOriginal73 256 1024) s a.val :=
    ⟨a.property,safePrepareOriginal73 rest 256 1024 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate73 256 1024) t b.val :=
    ⟨b.property,safePrepareCandidate73 rest 256 1024 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal73
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate73
    rfl
  have axesA := preparedOriginal73 rest 256 1024 s
  have axesB := preparedCandidate73 rest 256 1024 t
  have related0 (i : Nat) (inside : i < 131072) : a.val.mem "input1" i = b.val.mem "input1" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 524288) : a.val.mem "vto_copy_6" i = b.val.mem "candidate_vto_copy_6" i := by
    rw [ma,mb]
    exact same1 i inside
  obtain ⟨c,d,nextA,nextB,cellWords,frameA,frameB⟩ :=
    executeMatrixBody73 rest limits 256 1024 a.val b.val axesA axesB (by decide) (by decide)
      cap_input1 cap_vto_copy_6 cap_input1 cap_candidate_vto_copy_6 cap_vmm_4 cap_candidate_vmm_4 related0 related1
  have originalTrace : Trace (model rest) limits original73.surfaceBody s c := by
    rw [← widthOriginal73_exact, splitOriginal73]
    exact tracedA.concat nextA
  have candidateTrace : Trace (model rest) limits candidate73.surfaceBody t d := by
    rw [← widthCandidate73_exact, splitCandidate73]
    exact tracedB.concat nextB
  exact ⟨c,d,originalTrace,candidateTrace,readMatrix73 c d cellWords,
    preserveMatrix73 "vmm_4" s a.val c ma frameA,
    preserveMatrix73 "candidate_vmm_4" t b.val d mb frameB⟩

#axiomsClean readMatrix73
#axiomsClean preserveMatrix73
#axiomsClean executeMatrixBody73
#axiomsClean pairedStage73
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
