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

def widthOriginal87 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_10_ptr : RegionName := "vbmm_10"
  triton {
    r87_row = tl.arange($(rows))
    r87_col = tl.arange($(cols))
    r87_lane = tl.arange($(128))
    for r87_group in range($(8)) {
      r87_left = tl.load($(vto_copy_22_ptr) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r87_right = tl.load($(vmm_4_ptr) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r87_value = tl.dot(r87_left, r87_right)
      r87_value = r87_value.to(tl.bfloat16)
      tl.store($(vbmm_10_ptr) + ((r87_group * $(16384)) + (r87_row[:, None] * $(128)) + r87_col[None, :]), r87_value)
    }
  }

theorem widthOriginal87_exact : widthOriginal87 128 128=original87 := rfl

def startOriginal87 (rows cols : Nat) := (widthOriginal87 rows cols).surfaceBody.take 3

def bodyOriginal87 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal87 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal87 (rows cols : Nat) :
    (widthOriginal87 rows cols).surfaceBody = startOriginal87 rows cols ++
      [.forRangeDyn "r87_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal87 rows cols)] := rfl

structure AxesOriginal87 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r87_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r87_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r87_lane"=some (fun i=>i.1.val)

def prepareOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal87 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal87,widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal87 rows cols (prepareOriginal87 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal87,State.setReg]

theorem safePrepareOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal87 rows cols) s := by
  simp [startOriginal87,widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal87 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal87 rows cols) (s.setReg "r87_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal87,widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal87 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "vto_copy_22") (source1 : 262144≤b "vmm_4") (out : 131072≤b "vbmm_10") :
    Safety.traceSafeList (model rest) b (bodyOriginal87 rows cols) (s.setReg "r87_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal87,widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal87 rows cols s) :
    AxesOriginal87 rows cols (workOriginal87 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal87,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal87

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

def widthCandidate87 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_10_ptr : RegionName := "candidate_vbmm_10"
  triton {
    r87_row = tl.arange($(rows))
    r87_col = tl.arange($(cols))
    r87_lane = tl.arange($(128))
    for r87_group in range($(8)) {
      r87_left = tl.load($(candidate_vto_copy_22_ptr) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r87_right = tl.load($(candidate_vmm_4_ptr) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r87_value = tl.dot(r87_left, r87_right)
      r87_value = r87_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_10_ptr) + ((r87_group * $(16384)) + (r87_row[:, None] * $(128)) + r87_col[None, :]), r87_value)
    }
  }

theorem widthCandidate87_exact : widthCandidate87 128 128=candidate87 := rfl

def startCandidate87 (rows cols : Nat) := (widthCandidate87 rows cols).surfaceBody.take 3

def bodyCandidate87 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate87 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate87 (rows cols : Nat) :
    (widthCandidate87 rows cols).surfaceBody = startCandidate87 rows cols ++
      [.forRangeDyn "r87_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate87 rows cols)] := rfl

structure AxesCandidate87 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r87_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r87_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r87_lane"=some (fun i=>i.1.val)

def prepareCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate87 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate87,widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate87 rows cols (prepareCandidate87 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate87,State.setReg]

theorem safePrepareCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate87 rows cols) s := by
  simp [startCandidate87,widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate87 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate87 rows cols) (s.setReg "r87_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate87,widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate87 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_22") (source1 : 262144≤b "candidate_vmm_4") (out : 131072≤b "candidate_vbmm_10") :
    Safety.traceSafeList (model rest) b (bodyCandidate87 rows cols) (s.setReg "r87_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate87,widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate87 rows cols s) :
    AxesCandidate87 rows cols (workCandidate87 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate87,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate87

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

def address87 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address87_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address87 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address87 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues87 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal87 rows cols s) (b : AxesCandidate87 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<131072 → s.mem "vto_copy_22" off=t.mem "candidate_vto_copy_22" off) (same1 : ∀ off, off<262144 → s.mem "vmm_4" off=t.mem "candidate_vmm_4" off) (i : TileIndex [rows,cols]) :
    (workOriginal87 rest rows cols s group a).val.mem "vbmm_10" (address87 group i) =
      (workCandidate87 rest rows cols t group b).val.mem "candidate_vbmm_10" (address87 group i) := by
  simp only [workOriginal87,workCandidate87]
  erw [State.scatter_readback "vbmm_10" (address87 group) _ _ i (address87_injective group colsFit),
      State.scatter_readback "candidate_vbmm_10" (address87 group) _ _ i (address87_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal87 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_10" ∨ ∀ i : TileIndex [rows,cols], off≠address87 group i) :
    (workOriginal87 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal87]
  exact State.scatter_frame "vbmm_10" (address87 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate87 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate87 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_10" ∨ ∀ i : TileIndex [rows,cols], off≠address87 group i) :
    (workCandidate87 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate87]
  exact State.scatter_frame "candidate_vbmm_10" (address87 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues87
#axiomsClean matrixFrameOriginal87
#axiomsClean matrixFrameCandidate87
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written87 : RegionPair := ⟨"vbmm_10","candidate_vbmm_10",131072⟩


private theorem blockAddress87 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress87 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal87 128 128 a
  axesB : AxesCandidate87 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_10" i=b.mem "candidate_vbmm_10" i
  frameA : ∀ (r : RegionName) i, written87.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written87.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal87 prepareCandidate87 workOriginal87 workCandidate87 in
theorem pairedStage87 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_22 : 131072 ≤ limits "vto_copy_22") (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_candidate_vto_copy_22 : 131072 ≤ limits "candidate_vto_copy_22") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_vbmm_10 : 131072 ≤ limits "vbmm_10") (cap_candidate_vbmm_10 : 131072 ≤ limits "candidate_vbmm_10") (same0 : ∀ off, off < 131072 → s.mem "vto_copy_22" off = t.mem "candidate_vto_copy_22" off) (same1 : ∀ off, off < 262144 → s.mem "vmm_4" off = t.mem "candidate_vmm_4" off) :
    ∃ a b, StageResult (model rest) limits original87.surfaceBody candidate87.surfaceBody written87 s t a b := by
  let a := prepareOriginal87 rest 128 128 s
  let b := prepareCandidate87 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal87 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal87 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate87 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate87 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal87
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate87
    rfl
  have axesA := preparedOriginal87 rest 128 128 s
  have axesB := preparedCandidate87 rest 128 128 t
  have progress : MatrixProgress87 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress87 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal87 128 128) (p.setReg "r87_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate87 128 128) (q.setReg "r87_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress87 s t (g+1) c d := by
    let c := workOriginal87 rest 128 128 p g known.axesA
    let d := workCandidate87 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal87 128 128) (p.setReg "r87_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal87 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_22 cap_vmm_4 cap_vbmm_10⟩
    have nextB : Trace (model rest) limits (bodyCandidate87 128 128) (q.setReg "r87_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate87 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_22 cap_candidate_vmm_4 cap_candidate_vbmm_10⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vto_copy_22" i = q.mem "candidate_vto_copy_22" i := by
      rw [known.frameA "vto_copy_22" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_22" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vmm_4" i = q.mem "candidate_vmm_4" i := by
      rw [known.frameA "vmm_4" i (Or.inl (by decide)),known.frameB "candidate_vmm_4" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal87 rest 128 128 p g known.axesA,
      stableAxesCandidate87 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address87 g i := by unfold address87; omega
        rw [matrixFrameOriginal87 rest 128 128 p g known.axesA "vbmm_10" off (Or.inr outside),
            matrixFrameCandidate87 rest 128 128 q g known.axesB "candidate_vbmm_10" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address87 g i=off := by
          unfold address87
          have localEq := blockAddress87 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues87 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_10" ∨ ∀ i : TileIndex [128,128], off≠address87 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address87
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal87 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_10" ∨ ∀ i : TileIndex [128,128], off≠address87 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address87
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate87 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r87_group" 8
    (bodyOriginal87 128 128) (bodyCandidate87 128 128) (MatrixProgress87 s t) advance a.val b.val progress
  rw [←widthOriginal87_exact,←widthCandidate87_exact,splitOriginal87,splitCandidate87]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage87
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
