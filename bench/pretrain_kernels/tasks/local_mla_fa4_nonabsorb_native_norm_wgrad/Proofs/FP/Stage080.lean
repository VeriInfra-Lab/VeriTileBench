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

def widthOriginal80 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vmul_21_ptr : RegionName := "vmul_21"
  let vbmm_8_ptr : RegionName := "vbmm_8"
  triton {
    r80_row = tl.arange($(rows))
    r80_col = tl.arange($(cols))
    r80_lane = tl.arange($(128))
    for r80_group in range($(8)) {
      r80_left = tl.load($(vto_copy_24_ptr) + (((((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) % $(192))), dtype=tl.float32)
      r80_right = tl.load($(vmul_21_ptr) + (((((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) % $(128))), dtype=tl.float32)
      r80_value = tl.dot(r80_left, r80_right)
      r80_value = r80_value.to(tl.float32)
      tl.store($(vbmm_8_ptr) + ((r80_group * $(24576)) + (r80_row[:, None] * $(128)) + r80_col[None, :]), r80_value)
    }
  }

theorem widthOriginal80_exact : widthOriginal80 192 128=original80 := rfl

def startOriginal80 (rows cols : Nat) := (widthOriginal80 rows cols).surfaceBody.take 3

def bodyOriginal80 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal80 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal80 (rows cols : Nat) :
    (widthOriginal80 rows cols).surfaceBody = startOriginal80 rows cols ++
      [.forRangeDyn "r80_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyOriginal80 rows cols)] := rfl

structure AxesOriginal80 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r80_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r80_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r80_lane"=some (fun i=>i.1.val)

def prepareOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal80 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal80,widthOriginal80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal80 rows cols (prepareOriginal80 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal80,State.setReg]

theorem safePrepareOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal80 rows cols) s := by
  simp [startOriginal80,widthOriginal80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal80 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal80 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal80,widthOriginal80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal80 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vto_copy_24") (source1 : 131072≤b "vmul_21") (out : 196608≤b "vbmm_8") :
    Safety.traceSafeList (model rest) b (bodyOriginal80 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal80,widthOriginal80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal80 rows cols s) :
    AxesOriginal80 rows cols (workOriginal80 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal80,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal80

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

def widthCandidate80 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  let candidate_vbmm_8_ptr : RegionName := "candidate_vbmm_8"
  triton {
    r80_row = tl.arange($(rows))
    r80_col = tl.arange($(cols))
    r80_lane = tl.arange($(128))
    for r80_group in range($(8)) {
      r80_left = tl.load($(candidate_vto_copy_24_ptr) + (((((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) / $(24576)) % $(8)) * $(24576)) + ((((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r80_group % $(8)) * $(24576)) + (r80_lane[None, :] * $(192)) + r80_row[:, None]) % $(192))), dtype=tl.float32)
      r80_right = tl.load($(candidate_vmul_21_ptr) + (((((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r80_group % $(8)) * $(16384)) + (r80_lane[:, None] * $(128)) + r80_col[None, :]) % $(128))), dtype=tl.float32)
      r80_value = tl.dot(r80_left, r80_right)
      r80_value = r80_value.to(tl.float32)
      tl.store($(candidate_vbmm_8_ptr) + ((r80_group * $(24576)) + (r80_row[:, None] * $(128)) + r80_col[None, :]), r80_value)
    }
  }

theorem widthCandidate80_exact : widthCandidate80 192 128=candidate80 := rfl

def startCandidate80 (rows cols : Nat) := (widthCandidate80 rows cols).surfaceBody.take 3

def bodyCandidate80 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate80 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate80 (rows cols : Nat) :
    (widthCandidate80 rows cols).surfaceBody = startCandidate80 rows cols ++
      [.forRangeDyn "r80_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate80 rows cols)] := rfl

structure AxesCandidate80 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r80_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r80_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r80_lane"=some (fun i=>i.1.val)

def prepareCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate80 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate80,widthCandidate80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate80 rows cols (prepareCandidate80 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate80,State.setReg]

theorem safePrepareCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate80 rows cols) s := by
  simp [startCandidate80,widthCandidate80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate80 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate80 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate80,widthCandidate80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate80 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤192) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "candidate_vto_copy_24") (source1 : 131072≤b "candidate_vmul_21") (out : 196608≤b "candidate_vbmm_8") :
    Safety.traceSafeList (model rest) b (bodyCandidate80 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate80,widthCandidate80,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate80 rows cols s) :
    AxesCandidate80 rows cols (workCandidate80 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate80,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate80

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

def address80 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*24576+i.1.val*128+i.2.1.val

theorem address80_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address80 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address80 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues80 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal80 rows cols s) (b : AxesCandidate80 rows cols t)
    (rowsFit : rows≤192) (colsFit : cols≤128)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_24" off=t.mem "candidate_vto_copy_24" off) (same1 : ∀ off, off<131072 → s.mem "vmul_21" off=t.mem "candidate_vmul_21" off) (i : TileIndex [rows,cols]) :
    (workOriginal80 rest rows cols s group a).val.mem "vbmm_8" (address80 group i) =
      (workCandidate80 rest rows cols t group b).val.mem "candidate_vbmm_8" (address80 group i) := by
  simp only [workOriginal80,workCandidate80]
  erw [State.scatter_readback "vbmm_8" (address80 group) _ _ i (address80_injective group colsFit),
      State.scatter_readback "candidate_vbmm_8" (address80 group) _ _ i (address80_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal80 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_8" ∨ ∀ i : TileIndex [rows,cols], off≠address80 group i) :
    (workOriginal80 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal80]
  exact State.scatter_frame "vbmm_8" (address80 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate80 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate80 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_8" ∨ ∀ i : TileIndex [rows,cols], off≠address80 group i) :
    (workCandidate80 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate80]
  exact State.scatter_frame "candidate_vbmm_8" (address80 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues80
#axiomsClean matrixFrameOriginal80
#axiomsClean matrixFrameCandidate80
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written80 : RegionPair := ⟨"vbmm_8","candidate_vbmm_8",196608⟩


private theorem blockAddress80 (off : Nat) (inside : off < 24576) :
    (DenseTile.matrixIndex 192 128 off inside).1.val*128+
      (DenseTile.matrixIndex 192 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 192 128 off inside

structure MatrixProgress80 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal80 192 128 a
  axesB : AxesCandidate80 192 128 b
  values : ∀ i, i < g*24576 → a.mem "vbmm_8" i=b.mem "candidate_vbmm_8" i
  frameA : ∀ (r : RegionName) i, written80.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written80.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal80 prepareCandidate80 workOriginal80 workCandidate80 in
theorem pairedStage80 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_vmul_21 : 131072 ≤ limits "vmul_21") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (cap_candidate_vmul_21 : 131072 ≤ limits "candidate_vmul_21") (cap_vbmm_8 : 196608 ≤ limits "vbmm_8") (cap_candidate_vbmm_8 : 196608 ≤ limits "candidate_vbmm_8") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_24" off = t.mem "candidate_vto_copy_24" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_21" off = t.mem "candidate_vmul_21" off) :
    ∃ a b, StageResult (model rest) limits original80.surfaceBody candidate80.surfaceBody written80 s t a b := by
  let a := prepareOriginal80 rest 192 128 s
  let b := prepareCandidate80 rest 192 128 t
  have tracedA : Trace (model rest) limits (startOriginal80 192 128) s a.val :=
    ⟨a.property,safePrepareOriginal80 rest 192 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate80 192 128) t b.val :=
    ⟨b.property,safePrepareCandidate80 rest 192 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal80
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate80
    rfl
  have axesA := preparedOriginal80 rest 192 128 s
  have axesB := preparedCandidate80 rest 192 128 t
  have progress : MatrixProgress80 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 8)
      (known : MatrixProgress80 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal80 192 128) (p.setReg "r80_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate80 192 128) (q.setReg "r80_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress80 s t (g+1) c d := by
    let c := workOriginal80 rest 192 128 p g known.axesA
    let d := workCandidate80 rest 192 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal80 192 128) (p.setReg "r80_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal80 rest 192 128 p g known.axesA limits (by decide) (by decide) inside cap_vto_copy_24 cap_vmul_21 cap_vbmm_8⟩
    have nextB : Trace (model rest) limits (bodyCandidate80 192 128) (q.setReg "r80_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate80 rest 192 128 q g known.axesB limits (by decide) (by decide) inside cap_candidate_vto_copy_24 cap_candidate_vmul_21 cap_candidate_vbmm_8⟩
    have related0 (i : Nat) (lives : i < 196608) : p.mem "vto_copy_24" i = q.mem "candidate_vto_copy_24" i := by
      rw [known.frameA "vto_copy_24" i (Or.inl (by decide)),known.frameB "candidate_vto_copy_24" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 131072) : p.mem "vmul_21" i = q.mem "candidate_vmul_21" i := by
      rw [known.frameA "vmul_21" i (Or.inl (by decide)),known.frameB "candidate_vmul_21" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal80 rest 192 128 p g known.axesA,
      stableAxesCandidate80 rest 192 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*24576
      · have outside (i : TileIndex [192,128]) : off≠address80 g i := by unfold address80; omega
        rw [matrixFrameOriginal80 rest 192 128 p g known.axesA "vbmm_8" off (Or.inr outside),
            matrixFrameCandidate80 rest 192 128 q g known.axesB "candidate_vbmm_8" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*24576
        have localBound : localOff < 24576 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 192 128 localOff localBound
        have address : address80 g i=off := by
          unfold address80
          have localEq := blockAddress80 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues80 rest 192 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_8" ∨ ∀ i : TileIndex [192,128], off≠address80 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address80
          change 196608 ≤ off at h
          omega
      exact (matrixFrameOriginal80 rest 192 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_8" ∨ ∀ i : TileIndex [192,128], off≠address80 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address80
          change 196608 ≤ off at h
          omega
      exact (matrixFrameCandidate80 rest 192 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r80_group" 8
    (bodyOriginal80 192 128) (bodyCandidate80 192 128) (MatrixProgress80 s t) advance a.val b.val progress
  rw [←widthOriginal80_exact,←widthCandidate80_exact,splitOriginal80,splitCandidate80]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage80
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
