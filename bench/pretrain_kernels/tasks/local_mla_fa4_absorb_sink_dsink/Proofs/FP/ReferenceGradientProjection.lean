import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vmm_5_ptr : RegionName := "vmm_5"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r62_row = tl.arange($(rows))
    r62_col = tl.arange($(cols))
    r62_lane = tl.arange($(512))
    r62_left = tl.load($(input1_ptr) + ((((((r62_row[:, None] * $(512)) + r62_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r62_row[:, None] * $(512)) + r62_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r62_row[:, None] * $(512)) + r62_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r62_right = tl.load($(vto_copy_6_ptr) + (((r62_lane[:, None] % $(512)) * $(1024)) + (r62_col[None, :] % $(1024))), dtype=tl.bfloat16)
    r62_value = tl.dot(r62_left, r62_right)
    r62_value = r62_value.to(tl.bfloat16)
    tl.store($(vmm_5_ptr) + ((r62_row[:, None] * $(1024)) + r62_col[None, :]), r62_value)
  }

theorem code_exact :  (code 256 1024).surfaceBody = (SourceLayout.original.drop 328).take 8 := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ bodyCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r62_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r62_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r62_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (bodyCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem evaluate_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024)
    (source0 : 131072≤b "input1") (source1 : 524288≤b "vto_copy_6") (out : 262144≤b "vmm_5") :
    Safety.traceSafeList (model rest) b (bodyCode rows cols) s := by
  simp [bodyCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

private abbrev limits := BufferBounds.bounds

attribute [local irreducible] prepare evaluate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) limits ((SourceLayout.original.drop 328).take 8) s t := by
  let p := prepare rest 256 1024 s
  let axes := axes_ready rest 256 1024 s
  let t := evaluate rest 256 1024 p.val axes
  have first : Trace (model rest) limits (axesCode 256 1024) s p.val :=
    ⟨p.property, prepare_safe rest 256 1024 s limits⟩
  have second : Trace (model rest) limits (bodyCode 256 1024) p.val t.val :=
    ⟨t.property, evaluate_safe rest 256 1024 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have complete : Trace (model rest) limits (code 256 1024).surfaceBody s t.val := by
    rw [partition]
    exact first.concat second
  exact ⟨t.val, code_exact ▸ complete⟩

#axiomsClean code_exact
#axiomsClean evaluate_safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientProjection
