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

def widthOriginal144 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vcat_6_ptr : RegionName := "vcat_6"
  let vmm_5_ptr : RegionName := "vmm_5"
  triton {
    r144_row = tl.arange($(rows))
    r144_col = tl.arange($(cols))
    r144_lane = tl.arange($(320))
    r144_left = tl.load($(vcat_6_ptr) + ((((((r144_row[:, None] * $(320)) + r144_lane[None, :]) / $(40960)) % $(2)) * $(40960)) + (((((r144_row[:, None] * $(320)) + r144_lane[None, :]) / $(320)) % $(128)) * $(320)) + (((r144_row[:, None] * $(320)) + r144_lane[None, :]) % $(320))), dtype=tl.bfloat16)
    r144_right = tl.load($(vto_copy_3_ptr) + (((r144_lane[:, None] % $(320)) * $(512)) + (r144_col[None, :] % $(512))), dtype=tl.bfloat16)
    r144_value = tl.dot(r144_left, r144_right)
    r144_value = r144_value.to(tl.bfloat16)
    tl.store($(vmm_5_ptr) + ((r144_row[:, None] * $(512)) + r144_col[None, :]), r144_value)
  }

theorem widthOriginal144_exact : widthOriginal144 256 512=original144 := rfl

def startOriginal144 (rows cols : Nat) := (widthOriginal144 rows cols).surfaceBody.take 3

def bodyOriginal144 (rows cols : Nat) := (widthOriginal144 rows cols).surfaceBody.drop 3

theorem splitOriginal144 (rows cols : Nat) :
    (widthOriginal144 rows cols).surfaceBody = startOriginal144 rows cols ++ bodyOriginal144 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal144 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r144_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r144_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [320] "r144_lane"=some (fun i=>i.1.val)

def prepareOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal144 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal144,widthOriginal144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal144 rows cols (prepareOriginal144 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal144,State.setReg]

theorem safePrepareOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal144 rows cols) s := by
  simp [startOriginal144,widthOriginal144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal144 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal144 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal144,widthOriginal144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal144 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 81920≤b "vcat_6") (source1 : 163840≤b "vto_copy_3") (out : 131072≤b "vmm_5") :
    Safety.traceSafeList (model rest) b (bodyOriginal144 rows cols) s := by
  simp [bodyOriginal144,widthOriginal144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkOriginal144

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

def widthCandidate144 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  triton {
    r144_row = tl.arange($(rows))
    r144_col = tl.arange($(cols))
    r144_lane = tl.arange($(320))
    r144_left = tl.load($(candidate_vcat_6_ptr) + ((((((r144_row[:, None] * $(320)) + r144_lane[None, :]) / $(40960)) % $(2)) * $(40960)) + (((((r144_row[:, None] * $(320)) + r144_lane[None, :]) / $(320)) % $(128)) * $(320)) + (((r144_row[:, None] * $(320)) + r144_lane[None, :]) % $(320))), dtype=tl.bfloat16)
    r144_right = tl.load($(candidate_vto_copy_3_ptr) + (((r144_lane[:, None] % $(320)) * $(512)) + (r144_col[None, :] % $(512))), dtype=tl.bfloat16)
    r144_value = tl.dot(r144_left, r144_right)
    r144_value = r144_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_5_ptr) + ((r144_row[:, None] * $(512)) + r144_col[None, :]), r144_value)
  }

theorem widthCandidate144_exact : widthCandidate144 256 512=candidate144 := rfl

def startCandidate144 (rows cols : Nat) := (widthCandidate144 rows cols).surfaceBody.take 3

def bodyCandidate144 (rows cols : Nat) := (widthCandidate144 rows cols).surfaceBody.drop 3

theorem splitCandidate144 (rows cols : Nat) :
    (widthCandidate144 rows cols).surfaceBody = startCandidate144 rows cols ++ bodyCandidate144 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate144 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r144_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r144_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [320] "r144_lane"=some (fun i=>i.1.val)

def prepareCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate144 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate144,widthCandidate144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate144 rows cols (prepareCandidate144 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate144,State.setReg]

theorem safePrepareCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate144 rows cols) s := by
  simp [startCandidate144,widthCandidate144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate144 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate144 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate144,widthCandidate144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate144 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 81920≤b "candidate_vcat_6") (source1 : 163840≤b "candidate_vto_copy_3") (out : 131072≤b "candidate_vmm_5") :
    Safety.traceSafeList (model rest) b (bodyCandidate144 rows cols) s := by
  simp [bodyCandidate144,widthCandidate144,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeWorkCandidate144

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

def address144 {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val*512+i.2.1.val

theorem address144_injective {rows cols : Nat} (fit : cols≤512) :
    Function.Injective (@address144 rows cols) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address144 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues144 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (a : AxesOriginal144 rows cols s) (b : AxesCandidate144 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤512)
    (same0 : ∀ off, off<81920 → s.mem "vcat_6" off=t.mem "candidate_vcat_6" off) (same1 : ∀ off, off<163840 → s.mem "vto_copy_3" off=t.mem "candidate_vto_copy_3" off) (i : TileIndex [rows,cols]) :
    (workOriginal144 rest rows cols s a).val.mem "vmm_5" (address144 i) =
      (workCandidate144 rest rows cols t b).val.mem "candidate_vmm_5" (address144 i) := by
  simp only [workOriginal144,workCandidate144]
  erw [State.scatter_readback "vmm_5" (address144) _ _ i (address144_injective colsFit),
      State.scatter_readback "candidate_vmm_5" (address144) _ _ i (address144_injective colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal144 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal144 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vmm_5" ∨ ∀ i : TileIndex [rows,cols], off≠address144 i) :
    (workOriginal144 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workOriginal144]
  exact State.scatter_frame "vmm_5" (address144) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate144 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate144 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vmm_5" ∨ ∀ i : TileIndex [rows,cols], off≠address144 i) :
    (workCandidate144 rest rows cols s axes).val.mem r off=s.mem r off := by
  simp only [workCandidate144]
  exact State.scatter_frame "candidate_vmm_5" (address144) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues144
#axiomsClean matrixFrameOriginal144
#axiomsClean matrixFrameCandidate144
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written144 : RegionPair := ⟨"vmm_5","candidate_vmm_5",131072⟩


private theorem blockAddress144 (off : Nat) (inside : off < 131072) :
    (DenseTile.matrixIndex 256 512 off inside).1.val*512+
      (DenseTile.matrixIndex 256 512 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 512 off inside

attribute [local irreducible] prepareOriginal144 prepareCandidate144 workOriginal144 workCandidate144 in
theorem pairedStage144 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_6 : 81920 ≤ limits "vcat_6") (cap_vto_copy_3 : 163840 ≤ limits "vto_copy_3") (cap_candidate_vcat_6 : 81920 ≤ limits "candidate_vcat_6") (cap_candidate_vto_copy_3 : 163840 ≤ limits "candidate_vto_copy_3") (cap_vmm_5 : 131072 ≤ limits "vmm_5") (cap_candidate_vmm_5 : 131072 ≤ limits "candidate_vmm_5") (same0 : ∀ off, off < 81920 → s.mem "vcat_6" off = t.mem "candidate_vcat_6" off) (same1 : ∀ off, off < 163840 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits original144.surfaceBody candidate144.surfaceBody written144 s t a b := by
  let a := prepareOriginal144 rest 256 512 s
  let b := prepareCandidate144 rest 256 512 t
  have tracedA : Trace (model rest) limits (startOriginal144 256 512) s a.val :=
    ⟨a.property,safePrepareOriginal144 rest 256 512 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate144 256 512) t b.val :=
    ⟨b.property,safePrepareCandidate144 rest 256 512 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal144
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate144
    rfl
  have axesA := preparedOriginal144 rest 256 512 s
  have axesB := preparedCandidate144 rest 256 512 t
  have related0 (i : Nat) (inside : i < 81920) : a.val.mem "vcat_6" i = b.val.mem "candidate_vcat_6" i := by
    rw [ma,mb]
    exact same0 i inside
  have related1 (i : Nat) (inside : i < 163840) : a.val.mem "vto_copy_3" i = b.val.mem "candidate_vto_copy_3" i := by
    rw [ma,mb]
    exact same1 i inside
  let c := workOriginal144 rest 256 512 a.val axesA
  let d := workCandidate144 rest 256 512 b.val axesB
  have nextA : Trace (model rest) limits (bodyOriginal144 256 512) a.val c.val :=
    ⟨c.property, safeWorkOriginal144 rest 256 512 a.val axesA limits (by decide) (by decide) cap_vcat_6 cap_vto_copy_3 cap_vmm_5⟩
  have nextB : Trace (model rest) limits (bodyCandidate144 256 512) b.val d.val :=
    ⟨d.property, safeWorkCandidate144 rest 256 512 b.val axesB limits (by decide) (by decide) cap_candidate_vcat_6 cap_candidate_vto_copy_3 cap_candidate_vmm_5⟩
  rw [←widthOriginal144_exact,←widthCandidate144_exact,splitOriginal144,splitCandidate144]
  refine ⟨c.val,d.val,tracedA.concat nextA,tracedB.concat nextB,?_,?_,?_⟩
  · intro off inside
    let i := DenseTile.matrixIndex 256 512 off inside
    have addr : address144 i=off := blockAddress144 off inside
    rw [←addr]
    exact matrixValues144 rest 256 512 a.val b.val axesA axesB (by decide) (by decide) related0 related1 i
  · intro r off outside
    have unmodified : r≠"vmm_5" ∨ ∀ i : TileIndex [256,512], off≠address144 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address144
        change 131072 ≤ off at h
        omega
    exact (matrixFrameOriginal144 rest 256 512 a.val axesA r off unmodified).trans (congrFun (congrFun ma r) off)
  · intro r off outside
    have unmodified : r≠"candidate_vmm_5" ∨ ∀ i : TileIndex [256,512], off≠address144 i := by
      rcases outside with h|h
      · exact Or.inl h
      · right
        intro i
        have hrow := i.1.isLt
        have hcol := i.2.1.isLt
        unfold address144
        change 131072 ≤ off at h
        omega
    exact (matrixFrameCandidate144 rest 256 512 b.val axesB r off unmodified).trans (congrFun (congrFun mb r) off)

#axiomsClean pairedStage144
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
