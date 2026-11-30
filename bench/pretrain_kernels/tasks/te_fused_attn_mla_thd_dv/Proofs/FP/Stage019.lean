import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dv.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal19 (rows cols : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r19_row = tl.arange($(rows))
    r19_col = tl.arange($(cols))
    r19_lane = tl.arange($(128))
    for r19_group in range($(4)) {
      r19_left = tl.load($(vto_copy_1_ptr) + (((((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) / $(16384)) % $(4)) * $(16384)) + ((((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r19_right = tl.load($(input2_ptr) + (((((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r19_value = tl.dot(r19_left, r19_right)
      r19_value = r19_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r19_group * $(16384)) + (r19_row[:, None] * $(128)) + r19_col[None, :]), r19_value)
    }
  }

theorem widthOriginal19_exact : widthOriginal19 128 128=original19 := rfl

def startOriginal19 (rows cols : Nat) := (widthOriginal19 rows cols).surfaceBody.take 3

def bodyOriginal19 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal19 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal19 (rows cols : Nat) :
    (widthOriginal19 rows cols).surfaceBody = startOriginal19 rows cols ++
      [.forRangeDyn "r19_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyOriginal19 rows cols)] := rfl

structure AxesOriginal19 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r19_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r19_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r19_lane"=some (fun i=>i.1.val)

def prepareOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal19 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal19,widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal19 rows cols (prepareOriginal19 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal19,State.setReg]

theorem safePrepareOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal19 rows cols) s := by
  simp [startOriginal19,widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal19 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal19 rows cols) (s.setReg "r19_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal19,widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal19 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 65536≤b "vto_copy_1") (source1 : 65536≤b "input2") (out : 65536≤b "vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyOriginal19 rows cols) (s.setReg "r19_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal19,widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal19 rows cols s) :
    AxesOriginal19 rows cols (workOriginal19 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal19,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal19

end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate19 (rows cols : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r19_row = tl.arange($(rows))
    r19_col = tl.arange($(cols))
    r19_lane = tl.arange($(128))
    for r19_group in range($(4)) {
      r19_left = tl.load($(candidate_vto_copy_1_ptr) + (((((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) / $(16384)) % $(4)) * $(16384)) + ((((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r19_group % $(4)) * $(16384)) + (r19_lane[None, :] * $(128)) + r19_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r19_right = tl.load($(input2_ptr) + (((((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r19_group % $(4)) * $(16384)) + (r19_lane[:, None] * $(128)) + r19_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r19_value = tl.dot(r19_left, r19_right)
      r19_value = r19_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r19_group * $(16384)) + (r19_row[:, None] * $(128)) + r19_col[None, :]), r19_value)
    }
  }

theorem widthCandidate19_exact : widthCandidate19 128 128=candidate19 := rfl

def startCandidate19 (rows cols : Nat) := (widthCandidate19 rows cols).surfaceBody.take 3

def bodyCandidate19 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate19 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate19 (rows cols : Nat) :
    (widthCandidate19 rows cols).surfaceBody = startCandidate19 rows cols ++
      [.forRangeDyn "r19_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyCandidate19 rows cols)] := rfl

structure AxesCandidate19 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r19_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r19_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r19_lane"=some (fun i=>i.1.val)

def prepareCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate19 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate19,widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate19 rows cols (prepareCandidate19 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate19,State.setReg]

theorem safePrepareCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate19 rows cols) s := by
  simp [startCandidate19,widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate19 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate19 rows cols) (s.setReg "r19_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate19,widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate19 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 65536≤b "candidate_vto_copy_1") (source1 : 65536≤b "input2") (out : 65536≤b "candidate_vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyCandidate19 rows cols) (s.setReg "r19_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate19,widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate19 rows cols s) :
    AxesCandidate19 rows cols (workCandidate19 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate19,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate19

end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address19 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address19_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address19 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address19 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues19 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal19 rows cols s) (b : AxesCandidate19 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_1" off=t.mem "candidate_vto_copy_1" off) (same1 : ∀ off, off<65536 → s.mem "input2" off=t.mem "input2" off) (i : TileIndex [rows,cols]) :
    (workOriginal19 rest rows cols s group a).val.mem "vbmm_2" (address19 group i) =
      (workCandidate19 rest rows cols t group b).val.mem "candidate_vbmm_2" (address19 group i) := by
  simp only [workOriginal19,workCandidate19]
  erw [State.scatter_readback "vbmm_2" (address19 group) _ _ i (address19_injective group colsFit),
      State.scatter_readback "candidate_vbmm_2" (address19 group) _ _ i (address19_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal19 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address19 group i) :
    (workOriginal19 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal19]
  exact State.scatter_frame "vbmm_2" (address19 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate19 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate19 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address19 group i) :
    (workCandidate19 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate19]
  exact State.scatter_frame "candidate_vbmm_2" (address19 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues19
#axiomsClean matrixFrameOriginal19
#axiomsClean matrixFrameCandidate19
end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written19 : RegionPair := ⟨"vbmm_2","candidate_vbmm_2",65536⟩


private theorem blockAddress19 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress19 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal19 128 128 a
  axesB : AxesCandidate19 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_2" i=b.mem "candidate_vbmm_2" i
  frameA : ∀ (r : RegionName) i, written19.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written19.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal19 prepareCandidate19 workOriginal19 workCandidate19 in
theorem pairedStage19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_1 : 65536 ≤ limits "vto_copy_1") (cap_input2 : 65536 ≤ limits "input2") (cap_candidate_vto_copy_1 : 65536 ≤ limits "candidate_vto_copy_1") (cap_vbmm_2 : 65536 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 65536 ≤ limits "candidate_vbmm_2") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_1" off = t.mem "candidate_vto_copy_1" off) (same1 : ∀ off, off < 65536 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits original19.surfaceBody candidate19.surfaceBody written19 s t a b := by
  let a := prepareOriginal19 rest 128 128 s
  let b := prepareCandidate19 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal19 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal19 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate19 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate19 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal19
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate19
    rfl
  have axesA := preparedOriginal19 rest 128 128 s
  have axesB := preparedCandidate19 rest 128 128 t
  have progress : MatrixProgress19 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 4)
      (known : MatrixProgress19 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal19 128 128) (p.setReg "r19_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate19 128 128) (q.setReg "r19_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress19 s t (g+1) c d := by
    let c := workOriginal19 rest 128 128 p g known.axesA
    let d := workCandidate19 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal19 128 128) (p.setReg "r19_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal19 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_1 cap_input2 cap_vbmm_2⟩
    have nextB : Trace (model rest) limits (bodyCandidate19 128 128) (q.setReg "r19_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate19 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_1 cap_input2 cap_candidate_vbmm_2⟩
    have related0 (i : Nat) (lives : i < 65536) : p.mem "vto_copy_1" i = q.mem "candidate_vto_copy_1" i := by
      rw [known.frameA "vto_copy_1" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_1" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 65536) : p.mem "input2" i = q.mem "input2" i := by
      rw [known.frameA "input2" i (Or.inl (by decide)),known.frameB "input2" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal19 rest 128 128 p g known.axesA,
      stableAxesCandidate19 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address19 g i := by unfold address19; omega
        rw [matrixFrameOriginal19 rest 128 128 p g known.axesA "vbmm_2" off (Or.inr outside),
            matrixFrameCandidate19 rest 128 128 q g known.axesB "candidate_vbmm_2" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address19 g i=off := by
          unfold address19
          have localEq := blockAddress19 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues19 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address19 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address19
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal19 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address19 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address19
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate19 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r19_group" 4
    (bodyOriginal19 128 128) (bodyCandidate19 128 128) (MatrixProgress19 s t) advance a.val b.val progress
  rw [←widthOriginal19_exact,←widthCandidate19_exact,splitOriginal19,splitCandidate19]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage19
end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
