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

def widthOriginal84 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_9_ptr : RegionName := "vbmm_9"
  triton {
    r84_row = tl.arange($(rows))
    r84_col = tl.arange($(cols))
    r84_lane = tl.arange($(128))
    for r84_group in range($(8)) {
      r84_left = tl.load($(vto_copy_23_ptr) + (((((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r84_right = tl.load($(vmm_4_ptr) + (((((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r84_value = tl.dot(r84_left, r84_right)
      r84_value = r84_value.to(tl.bfloat16)
      tl.store($(vbmm_9_ptr) + ((r84_group * $(16384)) + (r84_row[:, None] * $(128)) + r84_col[None, :]), r84_value)
    }
  }

theorem widthOriginal84_exact : widthOriginal84 128 128=original84 := rfl

def startOriginal84 (rows cols : Nat) := (widthOriginal84 rows cols).surfaceBody.take 3

def bodyOriginal84 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal84 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal84 (rows cols : Nat) :
    (widthOriginal84 rows cols).surfaceBody = startOriginal84 rows cols ++
      [.forRangeDyn "r84_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal84 rows cols)] := rfl

structure AxesOriginal84 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r84_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r84_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r84_lane"=some (fun i=>i.1.val)

def prepareOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal84 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal84,widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal84 rows cols (prepareOriginal84 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal84,State.setReg]

theorem safePrepareOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal84 rows cols) s := by
  simp [startOriginal84,widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal84 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal84 rows cols) (s.setReg "r84_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal84,widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal84 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "vto_copy_23") (source1 : 262144≤b "vmm_4") (out : 131072≤b "vbmm_9") :
    Safety.traceSafeList (model rest) b (bodyOriginal84 rows cols) (s.setReg "r84_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal84,widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal84 rows cols s) :
    AxesOriginal84 rows cols (workOriginal84 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal84,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal84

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

def widthCandidate84 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_9_ptr : RegionName := "candidate_vbmm_9"
  triton {
    r84_row = tl.arange($(rows))
    r84_col = tl.arange($(cols))
    r84_lane = tl.arange($(128))
    for r84_group in range($(8)) {
      r84_left = tl.load($(candidate_vto_copy_23_ptr) + (((((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r84_group % $(8)) * $(16384)) + (r84_lane[None, :] * $(128)) + r84_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r84_right = tl.load($(candidate_vmm_4_ptr) + (((((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r84_group % $(8)) * $(16384)) + (r84_lane[:, None] * $(128)) + r84_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r84_value = tl.dot(r84_left, r84_right)
      r84_value = r84_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_9_ptr) + ((r84_group * $(16384)) + (r84_row[:, None] * $(128)) + r84_col[None, :]), r84_value)
    }
  }

theorem widthCandidate84_exact : widthCandidate84 128 128=candidate84 := rfl

def startCandidate84 (rows cols : Nat) := (widthCandidate84 rows cols).surfaceBody.take 3

def bodyCandidate84 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate84 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate84 (rows cols : Nat) :
    (widthCandidate84 rows cols).surfaceBody = startCandidate84 rows cols ++
      [.forRangeDyn "r84_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate84 rows cols)] := rfl

structure AxesCandidate84 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r84_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r84_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r84_lane"=some (fun i=>i.1.val)

def prepareCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate84 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate84 rows cols (prepareCandidate84 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate84,State.setReg]

theorem safePrepareCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate84 rows cols) s := by
  simp [startCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate84 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate84 rows cols) (s.setReg "r84_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate84 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_23") (source1 : 262144≤b "candidate_vmm_4") (out : 131072≤b "candidate_vbmm_9") :
    Safety.traceSafeList (model rest) b (bodyCandidate84 rows cols) (s.setReg "r84_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate84 rows cols s) :
    AxesCandidate84 rows cols (workCandidate84 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate84,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate84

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

def address84 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address84_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address84 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address84 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues84 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal84 rows cols s) (b : AxesCandidate84 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<131072 → s.mem "vto_copy_23" off=t.mem "candidate_vto_copy_23" off) (same1 : ∀ off, off<262144 → s.mem "vmm_4" off=t.mem "candidate_vmm_4" off) (i : TileIndex [rows,cols]) :
    (workOriginal84 rest rows cols s group a).val.mem "vbmm_9" (address84 group i) =
      (workCandidate84 rest rows cols t group b).val.mem "candidate_vbmm_9" (address84 group i) := by
  simp only [workOriginal84,workCandidate84]
  erw [State.scatter_readback "vbmm_9" (address84 group) _ _ i (address84_injective group colsFit),
      State.scatter_readback "candidate_vbmm_9" (address84 group) _ _ i (address84_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal84 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_9" ∨ ∀ i : TileIndex [rows,cols], off≠address84 group i) :
    (workOriginal84 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal84]
  exact State.scatter_frame "vbmm_9" (address84 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate84 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_9" ∨ ∀ i : TileIndex [rows,cols], off≠address84 group i) :
    (workCandidate84 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate84]
  exact State.scatter_frame "candidate_vbmm_9" (address84 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues84
#axiomsClean matrixFrameOriginal84
#axiomsClean matrixFrameCandidate84
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written84 : RegionPair := ⟨"vbmm_9","candidate_vbmm_9",131072⟩


private theorem blockAddress84 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress84 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal84 128 128 a
  axesB : AxesCandidate84 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_9" i=b.mem "candidate_vbmm_9" i
  frameA : ∀ (r : RegionName) i, written84.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written84.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal84 prepareCandidate84 workOriginal84 workCandidate84 in
theorem pairedStage84 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_23 : 131072 ≤ limits "vto_copy_23") (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_candidate_vto_copy_23 : 131072 ≤ limits "candidate_vto_copy_23") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_vbmm_9 : 131072 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 131072 ≤ limits "candidate_vbmm_9") (same0 : ∀ off, off < 131072 → s.mem "vto_copy_23" off = t.mem "candidate_vto_copy_23" off) (same1 : ∀ off, off < 262144 → s.mem "vmm_4" off = t.mem "candidate_vmm_4" off) :
    ∃ a b, StageResult (model rest) limits original84.surfaceBody candidate84.surfaceBody written84 s t a b := by
  let a := prepareOriginal84 rest 128 128 s
  let b := prepareCandidate84 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal84 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal84 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate84 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate84 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal84
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate84
    rfl
  have axesA := preparedOriginal84 rest 128 128 s
  have axesB := preparedCandidate84 rest 128 128 t
  have progress : MatrixProgress84 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress84 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal84 128 128) (p.setReg "r84_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate84 128 128) (q.setReg "r84_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress84 s t (g+1) c d := by
    let c := workOriginal84 rest 128 128 p g known.axesA
    let d := workCandidate84 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal84 128 128) (p.setReg "r84_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal84 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_23 cap_vmm_4 cap_vbmm_9⟩
    have nextB : Trace (model rest) limits (bodyCandidate84 128 128) (q.setReg "r84_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate84 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_23 cap_candidate_vmm_4 cap_candidate_vbmm_9⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vto_copy_23" i = q.mem "candidate_vto_copy_23" i := by
      rw [known.frameA "vto_copy_23" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_23" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vmm_4" i = q.mem "candidate_vmm_4" i := by
      rw [known.frameA "vmm_4" i (Or.inl (by decide)),known.frameB "candidate_vmm_4" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal84 rest 128 128 p g known.axesA,
      stableAxesCandidate84 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address84 g i := by unfold address84; omega
        rw [matrixFrameOriginal84 rest 128 128 p g known.axesA "vbmm_9" off (Or.inr outside),
            matrixFrameCandidate84 rest 128 128 q g known.axesB "candidate_vbmm_9" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address84 g i=off := by
          unfold address84
          have localEq := blockAddress84 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues84 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_9" ∨ ∀ i : TileIndex [128,128], off≠address84 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address84
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal84 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_9" ∨ ∀ i : TileIndex [128,128], off≠address84 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address84
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate84 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r84_group" 8
    (bodyOriginal84 128 128) (bodyCandidate84 128 128) (MatrixProgress84 s t) advance a.val b.val progress
  rw [←widthOriginal84_exact,←widthCandidate84_exact,splitOriginal84,splitCandidate84]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage84
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
