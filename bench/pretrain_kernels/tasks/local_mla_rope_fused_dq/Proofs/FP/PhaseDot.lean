import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PhaseInputs
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PositiveWord
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model phaseBase castPosition int_position ordered_single_product)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar, values -> dotValues
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def dotWidth (rows cols : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r6_row = tl.arange($(rows))
    r6_col = tl.arange($(cols))
    r6_lane = tl.arange($(1))
    for r6_group in range($(1)) {
      r6_left = tl.load($(vmul_ptr) + ((r6_row[:, None] + r6_lane[None, :]) % $(4)), dtype=tl.float32)
      r6_right = tl.load($(vto_copy_4_ptr) + (((r6_lane[:, None] * $(128)) + r6_col[None, :]) % $(128)), dtype=tl.float32)
      r6_value = tl.dot(r6_left, r6_right)
      r6_value = r6_value.to(tl.float32)
      tl.store($(vbmm_ptr) + ((r6_group * $(512)) + (r6_row[:, None] * $(128)) + r6_col[None, :]), r6_value)
    }
  }

theorem dotWidth_exact : dotWidth 4 128 = original6 := rfl

def dotHead (rows cols : Nat) := (dotWidth rows cols).surfaceBody.take 3

def dotInner (rows cols : Nat) : List ComputeStmt :=
  match ((dotWidth rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem dotPieces (rows cols : Nat) :
    (dotWidth rows cols).surfaceBody = dotHead rows cols ++
      [.forRangeDyn "r6_group" (.constNat 0) (.constNat 1) (.constNat 1) (dotInner rows cols)] := rfl

def dotPrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (dotHead rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [dotHead,dotWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,phaseBase,graphModel,graphScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

def dotWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (dotInner rows cols)
      ((dotPrepare rest rows cols s).val.setReg "r6_group" .nat [] (fun _=>0))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [dotPrepare,dotInner,dotWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,phaseBase,graphModel,graphScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem dotPrepareSafe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (dotHead rows cols) s := by
  simp [dotHead,dotWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,phaseBase,graphModel,graphScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

theorem dotWorkSafe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤4) (colsFit : cols≤128)
    (left : 4≤b "vmul") (right : 128≤b "vto_copy_4") (out : 512≤b "vbmm") :
    Safety.traceSafeList (model rest) b (dotInner rows cols)
      ((dotPrepare rest rows cols s).val.setReg "r6_group" .nat [] (fun _=>0)) := by
  simp [dotPrepare,dotInner,dotWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,phaseBase,graphModel,graphScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    exact (Nat.mod_lt _ (by decide : 0<4)).trans_le left
  · intro i
    exact (Nat.mod_lt _ (by decide : 0<128)).trans_le right
  · intro i j
    have ni := i.isLt
    have nj := j.isLt
    refine (show i.val*128+j.val<512 by omega).trans_le out

attribute [local irreducible] dotPrepare dotWork in
theorem dotWorkTrace (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤4) (colsFit : cols≤128)
    (left : 4≤b "vmul") (right : 128≤b "vto_copy_4") (out : 512≤b "vbmm") :
    Trace (model rest) b (dotWidth rows cols).surfaceBody s (dotWork rest rows cols s).val := by
  let init := dotPrepare rest rows cols s
  let work := dotWork rest rows cols s
  have head : Trace (model rest) b (dotHead rows cols) s init.val :=
    ⟨init.property,dotPrepareSafe rest rows cols s b⟩
  have next : run (model rest) (dotInner rows cols) (init.val.setReg "r6_group" .nat [] (fun _=>0))=
      some work.val := work.property
  have ran : range (model rest) "r6_group" 0 1 1 (dotInner rows cols) init.val=some work.val := by
    rw [range.eq_1]
    norm_num only [Nat.one_ne_zero,if_false,zero_lt_one,if_true,Nat.zero_add,next]
    change range (model rest) "r6_group" 1 1 1 (dotInner rows cols) work.val=some work.val
    rw [range.eq_1]
    simp
  have safe : Safety.rangeSafe (model rest) b "r6_group" 0 1 1 (dotInner rows cols) init.val := by
    rw [Safety.rangeSafe.eq_1]
    simp only [Nat.one_ne_zero,if_false,zero_lt_one,if_true,next,Nat.zero_add]
    refine ⟨dotWorkSafe rest rows cols s b rowsFit colsFit left right out,?_⟩
    rw [Safety.rangeSafe.eq_1]
    simp
  rw [dotPieces]
  exact head.concat (Trace.rangeStmt ran safe)

theorem run_dot (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (left : 4≤b "vmul") (right : 128≤b "vto_copy_4") (out : 512≤b "vbmm") :
    ∃ t, Trace (model rest) b original6.surfaceBody s t := by
  refine ⟨(dotWork rest 4 128 s).val, ?_⟩
  simpa only [dotWidth_exact] using dotWorkTrace rest 4 128 s b (by decide) (by decide) left right out

#axiomsClean run_dot

