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

def widthOriginal104 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vadd_8_ptr : RegionName := "vadd_8"
  let vbmm_14_ptr : RegionName := "vbmm_14"
  triton {
    r104_row = tl.arange($(rows))
    r104_col = tl.arange($(cols))
    r104_lane = tl.arange($(1024))
    for r104_group in range($(1)) {
      r104_left = tl.load($(vadd_8_ptr) + ((((((r104_row[:, None] * $(1024)) + r104_lane[None, :]) / $(1024)) % $(256)) * $(1024)) + (((((r104_row[:, None] * $(1024)) + r104_lane[None, :]) / $(128)) % $(8)) * $(128)) + (((r104_row[:, None] * $(1024)) + r104_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r104_right = tl.load($(vto_copy_5_ptr) + ((((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) % $(128)) * $(256)) + ((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r104_value = tl.dot(r104_left, r104_right)
      r104_value = r104_value.to(tl.bfloat16)
      tl.store($(vbmm_14_ptr) + ((r104_group * $(65536)) + (r104_row[:, None] * $(256)) + r104_col[None, :]), r104_value)
    }
  }

theorem widthOriginal104_exact : widthOriginal104 256 256=original104 := rfl

def startOriginal104 (rows cols : Nat) := (widthOriginal104 rows cols).surfaceBody.take 3

def bodyOriginal104 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal104 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal104 (rows cols : Nat) :
    (widthOriginal104 rows cols).surfaceBody = startOriginal104 rows cols ++
      [.forRangeDyn "r104_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyOriginal104 rows cols)] := rfl

structure AxesOriginal104 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r104_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r104_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r104_lane"=some (fun i=>i.1.val)

def prepareOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal104 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal104,widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal104 rows cols (prepareOriginal104 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal104,State.setReg]

theorem safePrepareOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal104 rows cols) s := by
  simp [startOriginal104,widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal104 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal104 rows cols) (s.setReg "r104_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal104,widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal104 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 262144≤b "vadd_8") (source1 : 524288≤b "vto_copy_5") (out : 65536≤b "vbmm_14") :
    Safety.traceSafeList (model rest) b (bodyOriginal104 rows cols) (s.setReg "r104_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal104,widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal104 rows cols s) :
    AxesOriginal104 rows cols (workOriginal104 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal104,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal104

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

def widthCandidate104 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vbmm_14_ptr : RegionName := "candidate_vbmm_14"
  triton {
    r104_row = tl.arange($(rows))
    r104_col = tl.arange($(cols))
    r104_lane = tl.arange($(1024))
    for r104_group in range($(1)) {
      r104_left = tl.load($(candidate_vadd_8_ptr) + ((((((r104_row[:, None] * $(1024)) + r104_lane[None, :]) / $(1024)) % $(256)) * $(1024)) + (((((r104_row[:, None] * $(1024)) + r104_lane[None, :]) / $(128)) % $(8)) * $(128)) + (((r104_row[:, None] * $(1024)) + r104_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r104_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) % $(128)) * $(256)) + ((((r104_col[None, :] * $(1024)) + r104_lane[:, None]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r104_value = tl.dot(r104_left, r104_right)
      r104_value = r104_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_14_ptr) + ((r104_group * $(65536)) + (r104_row[:, None] * $(256)) + r104_col[None, :]), r104_value)
    }
  }

theorem widthCandidate104_exact : widthCandidate104 256 256=candidate104 := rfl

def startCandidate104 (rows cols : Nat) := (widthCandidate104 rows cols).surfaceBody.take 3

def bodyCandidate104 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate104 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate104 (rows cols : Nat) :
    (widthCandidate104 rows cols).surfaceBody = startCandidate104 rows cols ++
      [.forRangeDyn "r104_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate104 rows cols)] := rfl

structure AxesCandidate104 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r104_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r104_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r104_lane"=some (fun i=>i.1.val)

def prepareCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate104 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate104,widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate104 rows cols (prepareCandidate104 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate104,State.setReg]

theorem safePrepareCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate104 rows cols) s := by
  simp [startCandidate104,widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate104 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate104 rows cols) (s.setReg "r104_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate104,widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate104 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<1)
    (source0 : 262144≤b "candidate_vadd_8") (source1 : 524288≤b "candidate_vto_copy_5") (out : 65536≤b "candidate_vbmm_14") :
    Safety.traceSafeList (model rest) b (bodyCandidate104 rows cols) (s.setReg "r104_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate104,widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate104 rows cols s) :
    AxesCandidate104 rows cols (workCandidate104 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate104,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate104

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

def address104 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*65536+i.1.val*256+i.2.1.val

theorem address104_injective {rows cols : Nat} (group : Nat) (fit : cols≤256) :
    Function.Injective (@address104 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address104 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues104 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal104 rows cols s) (b : AxesCandidate104 rows cols t)
    (rowsFit : rows≤256) (colsFit : cols≤256)
    (same0 : ∀ off, off<262144 → s.mem "vadd_8" off=t.mem "candidate_vadd_8" off) (same1 : ∀ off, off<524288 → s.mem "vto_copy_5" off=t.mem "candidate_vto_copy_5" off) (i : TileIndex [rows,cols]) :
    (workOriginal104 rest rows cols s group a).val.mem "vbmm_14" (address104 group i) =
      (workCandidate104 rest rows cols t group b).val.mem "candidate_vbmm_14" (address104 group i) := by
  simp only [workOriginal104,workCandidate104]
  erw [State.scatter_readback "vbmm_14" (address104 group) _ _ i (address104_injective group colsFit),
      State.scatter_readback "candidate_vbmm_14" (address104 group) _ _ i (address104_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal104 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_14" ∨ ∀ i : TileIndex [rows,cols], off≠address104 group i) :
    (workOriginal104 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal104]
  exact State.scatter_frame "vbmm_14" (address104 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate104 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate104 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_14" ∨ ∀ i : TileIndex [rows,cols], off≠address104 group i) :
    (workCandidate104 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate104]
  exact State.scatter_frame "candidate_vbmm_14" (address104 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues104
#axiomsClean matrixFrameOriginal104
#axiomsClean matrixFrameCandidate104
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written104 : RegionPair := ⟨"vbmm_14","candidate_vbmm_14",65536⟩


private theorem blockAddress104 (off : Nat) (inside : off < 65536) :
    (DenseTile.matrixIndex 256 256 off inside).1.val*256+
      (DenseTile.matrixIndex 256 256 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 256 256 off inside

structure MatrixProgress104 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal104 256 256 a
  axesB : AxesCandidate104 256 256 b
  values : ∀ i, i < g*65536 → a.mem "vbmm_14" i=b.mem "candidate_vbmm_14" i
  frameA : ∀ (r : RegionName) i, written104.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written104.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal104 prepareCandidate104 workOriginal104 workCandidate104 in
theorem pairedStage104 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_8 : 262144 ≤ limits "vadd_8") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vadd_8 : 262144 ≤ limits "candidate_vadd_8") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm_14 : 65536 ≤ limits "vbmm_14") (cap_candidate_vbmm_14 : 65536 ≤ limits "candidate_vbmm_14") (same0 : ∀ off, off < 262144 → s.mem "vadd_8" off = t.mem "candidate_vadd_8" off) (same1 : ∀ off, off < 524288 → s.mem "vto_copy_5" off = t.mem "candidate_vto_copy_5" off) :
    ∃ a b, StageResult (model rest) limits original104.surfaceBody candidate104.surfaceBody written104 s t a b := by
  let a := prepareOriginal104 rest 256 256 s
  let b := prepareCandidate104 rest 256 256 t
  have tracedA : Trace (model rest) limits (startOriginal104 256 256) s a.val :=
    ⟨a.property,safePrepareOriginal104 rest 256 256 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate104 256 256) t b.val :=
    ⟨b.property,safePrepareCandidate104 rest 256 256 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal104
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate104
    rfl
  have axesA := preparedOriginal104 rest 256 256 s
  have axesB := preparedCandidate104 rest 256 256 t
  have progress : MatrixProgress104 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 1)
      (known : MatrixProgress104 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal104 256 256) (p.setReg "r104_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate104 256 256) (q.setReg "r104_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress104 s t (g+1) c d := by
    let c := workOriginal104 rest 256 256 p g known.axesA
    let d := workCandidate104 rest 256 256 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal104 256 256) (p.setReg "r104_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal104 rest 256 256 p g known.axesA limits (by decide) (by decide) inside cap_vadd_8 cap_vto_copy_5 cap_vbmm_14⟩
    have nextB : Trace (model rest) limits (bodyCandidate104 256 256) (q.setReg "r104_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate104 rest 256 256 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vadd_8 cap_candidate_vto_copy_5 cap_candidate_vbmm_14⟩
    have related0 (i : Nat) (lives : i < 262144) : p.mem "vadd_8" i = q.mem "candidate_vadd_8" i := by
      rw [known.frameA "vadd_8" i (Or.inl (by decide)),known.frameB "candidate_vadd_8" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 524288) : p.mem "vto_copy_5" i = q.mem "candidate_vto_copy_5" i := by
      rw [known.frameA "vto_copy_5" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_5" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal104 rest 256 256 p g known.axesA,
      stableAxesCandidate104 rest 256 256 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*65536
      · have outside (i : TileIndex [256,256]) : off≠address104 g i := by unfold address104; omega
        rw [matrixFrameOriginal104 rest 256 256 p g known.axesA "vbmm_14" off (Or.inr outside),
            matrixFrameCandidate104 rest 256 256 q g known.axesB "candidate_vbmm_14" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*65536
        have localBound : localOff < 65536 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 256 256 localOff localBound
        have address : address104 g i=off := by
          unfold address104
          have localEq := blockAddress104 localOff localBound
          change i.1.val*256+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues104 rest 256 256 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_14" ∨ ∀ i : TileIndex [256,256], off≠address104 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address104
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal104 rest 256 256 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_14" ∨ ∀ i : TileIndex [256,256], off≠address104 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address104
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate104 rest 256 256 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r104_group" 1
    (bodyOriginal104 256 256) (bodyCandidate104 256 256) (MatrixProgress104 s t) advance a.val b.val progress
  rw [←widthOriginal104_exact,←widthCandidate104_exact,splitOriginal104,splitCandidate104]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage104
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
