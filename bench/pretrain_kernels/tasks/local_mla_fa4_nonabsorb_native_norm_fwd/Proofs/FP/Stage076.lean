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

def widthOriginal76 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vcat_4_ptr : RegionName := "vcat_4"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r76_row = tl.arange($(rows))
    r76_col = tl.arange($(cols))
    r76_lane = tl.arange($(1024))
    r76_left = tl.load($(vcat_4_ptr) + ((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r76_row[:, None] * $(1024)) + r76_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(128)) + (((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r76_row[:, None] * $(1024)) + r76_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r76_right = tl.load($(vto_copy_6_ptr) + (((r76_col[None, :] % $(512)) * $(1024)) + (r76_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r76_value = tl.dot(r76_left, r76_right)
    r76_value = r76_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r76_row[:, None] * $(512)) + r76_col[None, :]), r76_value)
  }

theorem widthOriginal76_exact : widthOriginal76 256 512=original76 := rfl

def startOriginal76 (rows cols : Nat) := (widthOriginal76 rows cols).surfaceBody.take 3

def bodyOriginal76 (rows cols : Nat) := (widthOriginal76 rows cols).surfaceBody.drop 3

theorem splitOriginal76 (rows cols : Nat) :
    (widthOriginal76 rows cols).surfaceBody = startOriginal76 rows cols ++ bodyOriginal76 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal76 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r76_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r76_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r76_lane"=some (fun i=>i.1.val)

def prepareOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal76,widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal76 rows cols (prepareOriginal76 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal76,State.setReg]

theorem safePrepareOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal76 rows cols) s := by
  simp [startOriginal76,widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal76 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal76,widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal76 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 262144≤b "vcat_4") (source1 : 524288≤b "vto_copy_6") (out : 131072≤b "vmm_3") :
    Safety.traceSafeList (model rest) b (bodyOriginal76 rows cols) s := by
  simp [bodyOriginal76,widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal76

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

def widthCandidate76 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r76_row = tl.arange($(rows))
    r76_col = tl.arange($(cols))
    r76_lane = tl.arange($(1024))
    r76_left = tl.load($(candidate_vcat_4_ptr) + ((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r76_row[:, None] * $(1024)) + r76_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(128)) + (((((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + (((((r76_row[:, None] * $(1024)) + r76_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r76_row[:, None] * $(1024)) + r76_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r76_right = tl.load($(candidate_vto_copy_6_ptr) + (((r76_col[None, :] % $(512)) * $(1024)) + (r76_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r76_value = tl.dot(r76_left, r76_right)
    r76_value = r76_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r76_row[:, None] * $(512)) + r76_col[None, :]), r76_value)
  }

theorem widthCandidate76_exact : widthCandidate76 256 512=candidate76 := rfl

def startCandidate76 (rows cols : Nat) := (widthCandidate76 rows cols).surfaceBody.take 3

def bodyCandidate76 (rows cols : Nat) := (widthCandidate76 rows cols).surfaceBody.drop 3

theorem splitCandidate76 (rows cols : Nat) :
    (widthCandidate76 rows cols).surfaceBody = startCandidate76 rows cols ++ bodyCandidate76 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate76 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r76_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r76_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r76_lane"=some (fun i=>i.1.val)

def prepareCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate76 rows cols (prepareCandidate76 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate76,State.setReg]

theorem safePrepareCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate76 rows cols) s := by
  simp [startCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate76 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 262144≤b "candidate_vcat_4") (source1 : 524288≤b "candidate_vto_copy_6") (out : 131072≤b "candidate_vmm_3") :
    Safety.traceSafeList (model rest) b (bodyCandidate76 rows cols) s := by
  simp [bodyCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate76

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

def address76 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*512+i.2.1.val

theorem address76_injective {rows cols : Nat} (fit : cols≤512) :
    Function.Injective (@address76 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address76 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues76 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal76 rows cols s) (b : AxesCandidate76 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤512)
    (same0 : ∀ off, off<262144 → s.mem "vcat_4" off=t.mem "candidate_vcat_4" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_6" off=t.mem "candidate_vto_copy_6" off) (i : TileIndex [rows,cols]) :
    (workOriginal76 rest rows cols s a).val.mem "vmm_3" (address76 i) =
      (workCandidate76 rest rows cols t b).val.mem "candidate_vmm_3" (address76 i) := by
  simp only [workOriginal76,workCandidate76]
  erw [State.scatter_readback "vmm_3" (address76) _ _ i (address76_injective colsFit),
      State.scatter_readback "candidate_vmm_3" (address76) _ _ i (address76_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal76 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal76 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address76 i) :
    (workOriginal76 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal76]
  exact State.scatter_frame "vmm_3" (address76) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate76 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate76 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address76 i) :
    (workCandidate76 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate76]
  exact State.scatter_frame "candidate_vmm_3" (address76) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues76
#axiomsClean matrixFrameOriginal76
#axiomsClean matrixFrameCandidate76
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written76 : RegionPair := ⟨"vmm_3","candidate_vmm_3",131072⟩


private theorem blockAddress76 (off : Nat) (inside : off < 131072) :
    (DenseTile.matrixIndex 256 512 off inside).1.val*512+
      (DenseTile.matrixIndex 256 512 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 512 off inside

attribute [local irreducible] prepareOriginal76 prepareCandidate76 workOriginal76 workCandidate76 in
theorem pairedStage76 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_4 : 262144 ≤ limits "vcat_4") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vcat_4 : 262144 ≤ limits "candidate_vcat_4") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (cap_vmm_3 : 131072 ≤ limits "vmm_3") (cap_candidate_vmm_3 : 131072 ≤ limits "candidate_vmm_3") (same0 : ∀ off, off < 262144 → s.mem "vcat_4" off = t.mem "candidate_vcat_4" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_6" off = t.mem "candidate_vto_copy_6" off) :
    ∃ a b, StageResult (model rest) limits original76.surfaceBody candidate76.surfaceBody written76 s t a b := by
  let a := prepareOriginal76 rest 256 512 s
  let b := prepareCandidate76 rest 256 512 t
  have tracedA : Trace (model rest) limits (startOriginal76 256 512) s a.val :=
    ⟨a.property,safePrepareOriginal76 rest 256 512 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate76 256 512) t b.val :=
    ⟨b.property,safePrepareCandidate76 rest 256 512 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal76
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate76
    rfl
  have axesA := preparedOriginal76 rest 256 512 s
  have axesB := preparedCandidate76 rest 256 512 t
  have related0 (i : Nat) (inside : i < 262144) : a.val.mem "vcat_4" i = b.val.mem "candidate_vcat_4" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 524288) : a.val.mem "vto_copy_6" i = b.val.mem "candidate_vto_copy_6" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal76 rest 256 512 a.val axesA
  let d := workCandidate76 rest 256 512 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal76 256 512) a.val c.val :=
    ⟨c.property, safeWorkOriginal76 rest 256 512 a.val axesA limits (by decide) (by decide) cap_vcat_4 cap_vto_copy_6 cap_vmm_3⟩
  have nextB : Trace (model rest) limits (bodyCandidate76 256 512) b.val d.val :=
    ⟨d.property, safeWorkCandidate76 rest 256 512 b.val axesB limits (by decide) (by decide) cap_candidate_vcat_4 cap_candidate_vto_copy_6 cap_candidate_vmm_3⟩
  rw [←widthOriginal76_exact,←widthCandidate76_exact,splitOriginal76,splitCandidate76]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex 256 512 off inside
    have addr : address76 i=off := blockAddress76 off inside
    rw [←addr]
    exact matrixValues76 rest 256 512 a.val b.val axesA axesB (by decide) (by decide) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_3" ∨ ∀ i : TileIndex [256,512], off≠address76 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address76
        change 131072 ≤ off at h
        omega
    exact (matrixFrameOriginal76 rest 256 512 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_3" ∨ ∀ i : TileIndex [256,512], off≠address76 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address76
        change 131072 ≤ off at h
        omega
    exact (matrixFrameCandidate76 rest 256 512 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

#axiomsClean pairedStage76
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
