import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal18 (rows cols : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let input3_ptr : RegionName := "input3"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r18_row = tl.arange($(rows))
    r18_col = tl.arange($(cols))
    r18_lane = tl.arange($(128))
    for r18_group in range($(4)) {
      r18_left = tl.load($(input3_ptr) + (((((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r18_right = tl.load($(input2_ptr) + (((((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) / $(128)) % $(128)) * $(512)) + ((((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) / $(16384)) % $(4)) * $(128)) + ((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r18_value = tl.dot(r18_left, r18_right)
      r18_value = r18_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r18_group * $(16384)) + (r18_row[:, None] * $(128)) + r18_col[None, :]), r18_value)
    }
  }

theorem widthOriginal18_exact : widthOriginal18 128 128=original18 := rfl

def startOriginal18 (rows cols : Nat) := (widthOriginal18 rows cols).surfaceBody.take 3

def bodyOriginal18 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal18 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal18 (rows cols : Nat) :
    (widthOriginal18 rows cols).surfaceBody = startOriginal18 rows cols ++
      [.forRangeDyn "r18_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyOriginal18 rows cols)] := rfl

structure AxesOriginal18 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r18_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r18_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r18_lane"=some (fun i=>i.1.val)

def prepareOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal18 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal18 rows cols (prepareOriginal18 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal18,State.setReg]

theorem safePrepareOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal18 rows cols) s := by
  simp [startOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal18 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal18 rows cols) (s.setReg "r18_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal18 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 65536≤b "input3") (source1 : 65536≤b "input2") (out : 65536≤b "vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyOriginal18 rows cols) (s.setReg "r18_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal18 rows cols s) :
    AxesOriginal18 rows cols (workOriginal18 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal18,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkOriginal18

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthCandidate18 (rows cols : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let input3_ptr : RegionName := "input3"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r18_row = tl.arange($(rows))
    r18_col = tl.arange($(cols))
    r18_lane = tl.arange($(128))
    for r18_group in range($(4)) {
      r18_left = tl.load($(input3_ptr) + (((((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r18_group % $(4)) * $(16384)) + (r18_row[:, None] * $(128)) + r18_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r18_right = tl.load($(input2_ptr) + (((((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) / $(128)) % $(128)) * $(512)) + ((((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) / $(16384)) % $(4)) * $(128)) + ((((r18_group % $(4)) * $(16384)) + (r18_col[None, :] * $(128)) + r18_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r18_value = tl.dot(r18_left, r18_right)
      r18_value = r18_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r18_group * $(16384)) + (r18_row[:, None] * $(128)) + r18_col[None, :]), r18_value)
    }
  }

theorem widthCandidate18_exact : widthCandidate18 128 128=candidate18 := rfl

def startCandidate18 (rows cols : Nat) := (widthCandidate18 rows cols).surfaceBody.take 3

def bodyCandidate18 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate18 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate18 (rows cols : Nat) :
    (widthCandidate18 rows cols).surfaceBody = startCandidate18 rows cols ++
      [.forRangeDyn "r18_group" (.constNat 0) (.constNat 4) (.constNat 1) (bodyCandidate18 rows cols)] := rfl

structure AxesCandidate18 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r18_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r18_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r18_lane"=some (fun i=>i.1.val)

def prepareCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate18 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate18,widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem preparedCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate18 rows cols (prepareCandidate18 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate18,State.setReg]

theorem safePrepareCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate18 rows cols) s := by
  simp [startCandidate18,widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate18 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate18 rows cols) (s.setReg "r18_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate18,widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,axes.row,axes.col,axes.reduction]
  rfl

theorem safeWorkCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate18 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<4)
    (source0 : 65536≤b "input3") (source1 : 65536≤b "input2") (out : 65536≤b "candidate_vbmm_2") :
    Safety.traceSafeList (model rest) b (bodyCandidate18 rows cols) (s.setReg "r18_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate18,widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate18 rows cols s) :
    AxesCandidate18 rows cols (workCandidate18 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate18,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]


#axiomsClean safeWorkCandidate18

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def address18 {rows cols : Nat} (group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*16384+i.1.val*128+i.2.1.val

theorem address18_injective {rows cols : Nat} (group : Nat) (fit : cols≤128) :
    Function.Injective (@address18 rows cols group) := by
  intro i j equal
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address18 at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem matrixValues18 (rest : Algebra Word) (rows cols : Nat) (s t : State Word) (group : Nat)
    (a : AxesOriginal18 rows cols s) (b : AxesCandidate18 rows cols t)
    (rowsFit : rows≤128) (colsFit : cols≤128)
    (same0 : ∀ off, off<65536 → s.mem "input3" off=t.mem "input3" off) (same1 : ∀ off, off<65536 → s.mem "input2" off=t.mem "input2" off) (i : TileIndex [rows,cols]) :
    (workOriginal18 rest rows cols s group a).val.mem "vbmm_2" (address18 group i) =
      (workCandidate18 rest rows cols t group b).val.mem "candidate_vbmm_2" (address18 group i) := by
  simp only [workOriginal18,workCandidate18]
  erw [State.scatter_readback "vbmm_2" (address18 group) _ _ i (address18_injective group colsFit),
      State.scatter_readback "candidate_vbmm_2" (address18 group) _ _ i (address18_injective group colsFit)]
  try dsimp only
  simp (disch := omega) only [same0,same1]

theorem matrixFrameOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesOriginal18 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address18 group i) :
    (workOriginal18 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workOriginal18]
  exact State.scatter_frame "vbmm_2" (address18 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

theorem matrixFrameCandidate18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat)
    (axes : AxesCandidate18 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address18 group i) :
    (workCandidate18 rest rows cols s group axes).val.mem r off=s.mem r off := by
  simp only [workCandidate18]
  exact State.scatter_frame "candidate_vbmm_2" (address18 group) _ _ r off
    (outside.imp_right fun h i _=>h i) _

#axiomsClean matrixValues18
#axiomsClean matrixFrameOriginal18
#axiomsClean matrixFrameCandidate18
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written18 : RegionPair := ⟨"vbmm_2","candidate_vbmm_2",65536⟩


private theorem blockAddress18 (off : Nat) (inside : off < 16384) :
    (DenseTile.matrixIndex 128 128 off inside).1.val*128+
      (DenseTile.matrixIndex 128 128 off inside).2.1.val=off := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.matrixIndex_offset 128 128 off inside

structure MatrixProgress18 (s t : State Word) (g : Nat) (a b : State Word) : Prop where
  axesA : AxesOriginal18 128 128 a
  axesB : AxesCandidate18 128 128 b
  values : ∀ i, i < g*16384 → a.mem "vbmm_2" i=b.mem "candidate_vbmm_2" i
  frameA : ∀ (r : RegionName) i, written18.OutsideOriginal r i → a.mem r i=s.mem r i
  frameB : ∀ (r : RegionName) i, written18.OutsideCandidate r i → b.mem r i=t.mem r i

attribute [local irreducible] prepareOriginal18 prepareCandidate18 workOriginal18 workCandidate18 in
theorem pairedStage18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input3 : 65536 ≤ limits "input3") (cap_input2 : 65536 ≤ limits "input2") (cap_vbmm_2 : 65536 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 65536 ≤ limits "candidate_vbmm_2") (same0 : ∀ off, off < 65536 → s.mem "input3" off = t.mem "input3" off) (same1 : ∀ off, off < 65536 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits original18.surfaceBody candidate18.surfaceBody written18 s t a b := by
  let a := prepareOriginal18 rest 128 128 s
  let b := prepareCandidate18 rest 128 128 t
  have tracedA : Trace (model rest) limits (startOriginal18 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal18 rest 128 128 s limits⟩
  have tracedB : Trace (model rest) limits (startCandidate18 128 128) t b.val :=
    ⟨b.property,safePrepareCandidate18 rest 128 128 t limits⟩
  have ma : a.val.mem=s.mem := by
    unfold a prepareOriginal18
    rfl
  have mb : b.val.mem=t.mem := by
    unfold b prepareCandidate18
    rfl
  have axesA := preparedOriginal18 rest 128 128 s
  have axesB := preparedCandidate18 rest 128 128 t
  have progress : MatrixProgress18 s t 0 a.val b.val :=
    ⟨axesA,axesB,fun i h=>False.elim (Nat.not_lt_zero i h),
      fun r i _=>congrFun (congrFun ma r) i,fun r i _=>congrFun (congrFun mb r) i⟩
  have advance (g : Nat) (p q : State Word) (inside : g < 4)
      (known : MatrixProgress18 s t g p q) :
      ∃ c d, Trace (model rest) limits (bodyOriginal18 128 128) (p.setReg "r18_group" .nat [] (fun _=>g)) c ∧
        Trace (model rest) limits (bodyCandidate18 128 128) (q.setReg "r18_group" .nat [] (fun _=>g)) d ∧
        MatrixProgress18 s t (g+1) c d := by
    let c := workOriginal18 rest 128 128 p g known.axesA
    let d := workCandidate18 rest 128 128 q g known.axesB
    have nextA : Trace (model rest) limits (bodyOriginal18 128 128) (p.setReg "r18_group" .nat [] (fun _=>g)) c.val :=
      ⟨c.property, safeWorkOriginal18 rest 128 128 p g known.axesA limits (by decide) (by decide) inside cap_input3 cap_input2 cap_vbmm_2⟩
    have nextB : Trace (model rest) limits (bodyCandidate18 128 128) (q.setReg "r18_group" .nat [] (fun _=>g)) d.val :=
      ⟨d.property, safeWorkCandidate18 rest 128 128 q g known.axesB limits (by decide) (by decide) inside cap_input3 cap_input2 cap_candidate_vbmm_2⟩
    have related0 (i : Nat) (lives : i < 65536) : p.mem "input3" i = q.mem "input3" i := by
      rw [known.frameA "input3" i (Or.inl (by decide)),known.frameB "input3" i (Or.inl (by decide))]
      exact same0 i lives
    have related1 (i : Nat) (lives : i < 65536) : p.mem "input2" i = q.mem "input2" i := by
      rw [known.frameA "input2" i (Or.inl (by decide)),known.frameB "input2" i (Or.inl (by decide))]
      exact same1 i lives
    refine ⟨c.val,d.val,nextA,nextB,stableAxesOriginal18 rest 128 128 p g known.axesA,
      stableAxesCandidate18 rest 128 128 q g known.axesB,?_,?_,?_⟩
    · intro off ready
      by_cases earlier : off < g*16384
      · have outside (i : TileIndex [128,128]) : off≠address18 g i := by unfold address18; omega
        rw [matrixFrameOriginal18 rest 128 128 p g known.axesA "vbmm_2" off (Or.inr outside),
            matrixFrameCandidate18 rest 128 128 q g known.axesB "candidate_vbmm_2" off (Or.inr outside)]
        exact known.values off earlier
      · let localOff := off-g*16384
        have localBound : localOff < 16384 := by unfold localOff; omega
        let i := DenseTile.matrixIndex 128 128 localOff localBound
        have address : address18 g i=off := by
          unfold address18
          have localEq := blockAddress18 localOff localBound
          change i.1.val*128+i.2.1.val=localOff at localEq
          unfold localOff at localEq
          omega
        rw [←address]
        exact matrixValues18 rest 128 128 p q g known.axesA known.axesB (by decide) (by decide) related0 related1 i
    · intro r off outside
      have unmodified : r≠"vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address18 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address18
          change 65536 ≤ off at h
          omega
      exact (matrixFrameOriginal18 rest 128 128 p g known.axesA r off unmodified).trans (known.frameA r off outside)
    · intro r off outside
      have unmodified : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠address18 g i := by
        rcases outside with h|h
        · exact Or.inl h
        · right
          intro i
          have hrow := i.1.isLt
          have hcol := i.2.1.isLt
          unfold address18
          change 65536 ≤ off at h
          omega
      exact (matrixFrameCandidate18 rest 128 128 q g known.axesB r off unmodified).trans (known.frameB r off outside)
  obtain ⟨c,d,ranA,ranB,finish⟩ := paired_loop (model rest) limits "r18_group" 4
    (bodyOriginal18 128 128) (bodyCandidate18 128 128) (MatrixProgress18 s t) advance a.val b.val progress
  rw [←widthOriginal18_exact,←widthCandidate18_exact,splitOriginal18,splitCandidate18]
  exact ⟨c,d,tracedA.concat ranA,tracedB.concat ranB,finish.values,finish.frameA,finish.frameB⟩

#axiomsClean pairedStage18
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
