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

def widthOriginal74 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_26_ptr : RegionName := "vto_copy_26"
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_6_ptr : RegionName := "vbmm_6"
  triton {
    r74_row = tl.arange($(rows))
    r74_col = tl.arange($(cols))
    r74_lane = tl.arange($(128))
    for r74_group in range($(8)) {
      r74_left = tl.load($(vto_copy_26_ptr) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r74_right = tl.load($(vmm_4_ptr) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r74_value = tl.dot(r74_left, r74_right)
      r74_value = r74_value.to(tl.bfloat16)
      tl.store($(vbmm_6_ptr) + ((r74_group * $(16384)) + (r74_row[:, None] * $(128)) + r74_col[None, :]), r74_value)
    }
  }

theorem widthOriginal74_exact : widthOriginal74 128 128=original74 := rfl

def startOriginal74 (rows cols : Nat) := (widthOriginal74 rows cols).surfaceBody.take 3

def bodyOriginal74 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal74 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal74 (rows cols : Nat) :
    (widthOriginal74 rows cols).surfaceBody = startOriginal74 rows cols ++
      [.forRangeDyn "r74_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal74 rows cols)] := rfl

structure AxesOriginal74 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r74_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r74_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r74_lane"=some (fun i=>i.1.val)

def prepareOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal74 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal74,widthOriginal74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal74 rows cols (prepareOriginal74 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal74,State.setReg]

theorem safePrepareOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal74 rows cols) s := by
  simp [startOriginal74,widthOriginal74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal74 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal74 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal74,widthOriginal74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal74 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "vto_copy_26") (source1 : 262144≤b "vmm_4") (out : 131072≤b "vbmm_6") :
    Safety.traceSafeList (model rest) b (bodyOriginal74 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal74,widthOriginal74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal74 rows cols s) :
    AxesOriginal74 rows cols (workOriginal74 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal74,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal74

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

def widthCandidate74 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  triton {
    r74_row = tl.arange($(rows))
    r74_col = tl.arange($(cols))
    r74_lane = tl.arange($(128))
    for r74_group in range($(8)) {
      r74_left = tl.load($(candidate_vto_copy_26_ptr) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r74_right = tl.load($(candidate_vmm_4_ptr) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
      r74_value = tl.dot(r74_left, r74_right)
      r74_value = r74_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_6_ptr) + ((r74_group * $(16384)) + (r74_row[:, None] * $(128)) + r74_col[None, :]), r74_value)
    }
  }

theorem widthCandidate74_exact : widthCandidate74 128 128=candidate74 := rfl

def startCandidate74 (rows cols : Nat) := (widthCandidate74 rows cols).surfaceBody.take 3

def bodyCandidate74 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate74 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate74 (rows cols : Nat) :
    (widthCandidate74 rows cols).surfaceBody = startCandidate74 rows cols ++
      [.forRangeDyn "r74_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate74 rows cols)] := rfl

structure AxesCandidate74 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r74_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r74_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r74_lane"=some (fun i=>i.1.val)

def prepareCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate74 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate74 rows cols (prepareCandidate74 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate74,State.setReg]

theorem safePrepareCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate74 rows cols) s := by
  simp [startCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate74 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate74 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate74 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_26") (source1 : 262144≤b "candidate_vmm_4") (out : 131072≤b "candidate_vbmm_6") :
    Safety.traceSafeList (model rest) b (bodyCandidate74 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate74 rows cols s) :
    AxesCandidate74 rows cols (workCandidate74 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate74,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate74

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

def address74 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address74_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address74 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address74 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues74 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal74 rows cols s) (b : AxesCandidate74 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<131072 → s.mem "vto_copy_26" off=t.mem "candidate_vto_copy_26" off) (same1 : ∀ off, off<262144 → s.mem "vmm_4" off=t.mem "candidate_vmm_4" off) (i : TileIndex [rows,cols]) :
    (workOriginal74 rest rows cols s group a).val.mem "vbmm_6" (address74 group i) =
      (workCandidate74 rest rows cols t group b).val.mem "candidate_vbmm_6" (address74 group i) := by
  simp only [workOriginal74,workCandidate74]
  erw [State.scatter_readback "vbmm_6" (address74 group) _ _ i (address74_injective group colsFit),
      State.scatter_readback "candidate_vbmm_6" (address74 group) _ _ i (address74_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal74 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_6" ∨ ∀ i : TileIndex [rows,cols], off≠address74 group i) :
    (workOriginal74 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal74]
  exact State.scatter_frame "vbmm_6" (address74 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate74 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_6" ∨ ∀ i : TileIndex [rows,cols], off≠address74 group i) :
    (workCandidate74 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate74]
  exact State.scatter_frame "candidate_vbmm_6" (address74 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues74
#axiomsClean matrixFrameOriginal74
#axiomsClean matrixFrameCandidate74
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written74 : RegionPair := ⟨"vbmm_6","candidate_vbmm_6",131072⟩


private theorem blockAddress74 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress74 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal74 128 128 a
  axesB : AxesCandidate74 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_6" i=b.mem "candidate_vbmm_6" i
  frameA : ∀ (r : RegionName) i, written74.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written74.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal74 prepareCandidate74 workOriginal74 workCandidate74 in
theorem pairedStage74 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_26 : 131072 ≤ limits "vto_copy_26") (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_candidate_vto_copy_26 : 131072 ≤ limits "candidate_vto_copy_26") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_vbmm_6 : 131072 ≤ limits "vbmm_6") (cap_candidate_vbmm_6 : 131072 ≤ limits "candidate_vbmm_6") (same0 : ∀ off, off < 131072 → s.mem "vto_copy_26" off = t.mem "candidate_vto_copy_26" off) (same1 : ∀ off, off < 262144 → s.mem "vmm_4" off = t.mem "candidate_vmm_4" off) :
    ∃ a b, StageResult (model rest) limits original74.surfaceBody candidate74.surfaceBody written74 s t a b := by
  let a := prepareOriginal74 rest 128 128 s
  let b := prepareCandidate74 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal74 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal74 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate74 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate74 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal74
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate74
    rfl
  have axesA := preparedOriginal74 rest 128 128 s
  have axesB := preparedCandidate74 rest 128 128 t
  have progress : MatrixProgress74 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress74 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal74 128 128) (p.setReg "r74_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate74 128 128) (q.setReg "r74_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress74 s t (g+1) c d := by
    let c := workOriginal74 rest 128 128 p g known.axesA
    let d := workCandidate74 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal74 128 128) (p.setReg "r74_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal74 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_26 cap_vmm_4 cap_vbmm_6⟩
    have nextB : Trace (model rest) limits (bodyCandidate74 128 128) (q.setReg "r74_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate74 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_26 cap_candidate_vmm_4 cap_candidate_vbmm_6⟩
    have related0 (i : Nat) (lives : i < 131072) : p.mem "vto_copy_26" i = q.mem "candidate_vto_copy_26" i := by
      rw [known.frameA "vto_copy_26" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_26" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 262144) : p.mem "vmm_4" i = q.mem "candidate_vmm_4" i := by
      rw [known.frameA "vmm_4" i (Or.inl (by decide)),known.frameB "candidate_vmm_4" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal74 rest 128 128 p g known.axesA,
      stableAxesCandidate74 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address74 g i := by unfold address74; omega
        rw [matrixFrameOriginal74 rest 128 128 p g known.axesA "vbmm_6" off (Or.inr outside),
            matrixFrameCandidate74 rest 128 128 q g known.axesB "candidate_vbmm_6" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address74 g i=off := by
          unfold address74
          have localEq := blockAddress74 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues74 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_6" ∨ ∀ i : TileIndex [128,128], off≠address74 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address74
          change 131072 ≤ off at h
          omega
      exact (matrixFrameOriginal74 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_6" ∨ ∀ i : TileIndex [128,128], off≠address74 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address74
          change 131072 ≤ off at h
          omega
      exact (matrixFrameCandidate74 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r74_group" 8
    (bodyOriginal74 128 128) (bodyCandidate74 128 128) (MatrixProgress74 s t) advance a.val b.val progress
  rw [←widthOriginal74_exact,←widthCandidate74_exact,splitOriginal74,splitCandidate74]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage74
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
