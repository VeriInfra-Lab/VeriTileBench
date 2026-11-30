import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AdjointMatrix.HeadValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := WitnessInput.bounds

private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vadd_12 : RegionName := "candidate_vadd_12"
  let candidate_vto_copy_5 : RegionName := "candidate_vto_copy_5"
  let candidate_vbmm_20 : RegionName := "candidate_vbmm_20"
  triton {
    r143_row = tl.arange($(rows))
    r143_col = tl.arange($(cols))
    r143_lane = tl.arange($(2048))
    for r143_group in range($(1)) {
      r143_left = tl.load($(candidate_vadd_12) + ((((((r143_row[:, None] * $(2048)) + r143_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((((r143_row[:, None] * $(2048)) + r143_lane[None, :]) / $(256)) % $(8)) * $(256)) + (((r143_row[:, None] * $(2048)) + r143_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r143_right = tl.load($(candidate_vto_copy_5) + ((((((r143_col[None, :] * $(2048)) + r143_lane[:, None]) / $(256)) % $(8)) * $(114688)) + ((((r143_col[None, :] * $(2048)) + r143_lane[:, None]) % $(256)) * $(256)) + ((((r143_col[None, :] * $(2048)) + r143_lane[:, None]) / $(2048)) % $(256)) + $(49152)), dtype=tl.bfloat16)
      r143_value = tl.dot(r143_left, r143_right)
      r143_value = r143_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_20) + ((r143_group * $(32768)) + (r143_row[:, None] * $(256)) + r143_col[None, :]), r143_value)
    }
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 736).take 4

private theorem source : (code 128 256).surfaceBody = chunk := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r143_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r143_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r143_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r143_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (bodyCode rows cols) (s.setReg "r143_group" .nat [] (fun _ => 0)) = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem evaluate_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256)
    (source0 : 262144 ≤ b "candidate_vadd_12") (source1 : 917504 ≤ b "candidate_vto_copy_5") (out : 32768 ≤ b "candidate_vbmm_20") :
    Safety.traceSafeList (model rest) b (bodyCode rows cols) (s.setReg "r143_group" .nat [] (fun _ => 0)) := by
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

private abbrev M (rest : Algebra Word) := primitive (withLog (profile rest))

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 917504 (fun j => bf (if j / 256 % 448 = 0 ∧ j % 256 = 0 then keyWord else plus16))

private theorem zero_product (i : Nat) (sign : Bool) :
    IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign))
      (FP.cast .fp32 .ieeeValue (if i / 256 % 448 = 0 ∧ i % 256 = 0 then keyWord else plus16))) := by
  split <;> cases sign <;> first
  | exact ⟨Bool.false, by decide +kernel⟩
  | exact ⟨Bool.true, by decide +kernel⟩

private theorem addr_injective :
    Function.Injective (fun i : TileIndex [128, 256] => i.1.val * 256 + i.2.1.val) := by
  intro x y e
  change x.1.val * 256 + x.2.1.val = y.1.val * 256 + y.2.1.val at e
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word_at (rest : Algebra Word) (s : State Word) (axes : Axes 128 256 s)
    (data : ZeroMemory s "candidate_vadd_12" 262144) (weights : Coefficients s)
    (i : TileIndex [128, 256]) :
    (evaluate (M rest) 128 256 s axes).val.mem "candidate_vbmm_20" (i.1.val * 256 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "candidate_vbmm_20" (fun j : TileIndex [128, 256] => j.1.val * 256 + j.2.1.val)
    _ _ i addr_injective]
  try dsimp only
  apply local_mla_fa4_absorb_varlen_dx.GradientZeroWords.bf16_dot (M rest)
  intro j
  let leftRow := i.1.val * 2048 + j.val
  let rightRow := i.2.1.val * 2048 + j.val
  let a := leftRow / 2048 % 128 * 2048 + leftRow / 256 % 8 * 256 + leftRow % 256
  let b := rightRow / 256 % 8 * 114688 + rightRow % 256 * 256 + rightRow / 2048 % 256 + 49152
  obtain ⟨sign, aw⟩ := data a (by dsimp [a]; omega)
  have bw := weights b (by dsimp [b]; omega)
  change IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vadd_12" a).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" b).read .bf16).bf))
  rw [aw, bw]
  simp only [read_bf]
  exact zero_product b sign

attribute [local irreducible] prepare evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : ZeroMemory s "candidate_vadd_12" 262144) (weights : Coefficients s) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vbmm_20" 32768 (fun _ => bf plus16) := by
  let p := prepare (M rest) 128 256 s
  let axes := axes_ready (M rest) 128 256 s
  let w := evaluate (M rest) 128 256 p.val axes
  have first : Trace (machine rest) limits (axesCode 128 256) s p.val :=
    ⟨p.property, prepare_safe (M rest) 128 256 s limits⟩
  have second : Trace (machine rest) limits (bodyCode 128 256) (p.val.setReg "r143_group" .nat [] (fun _ => 0)) w.val :=
    ⟨w.property, evaluate_safe (M rest) 128 256 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have loop := single_loop (machine rest) limits "r143_group" _ _ _ second
  have all : Trace (machine rest) limits (code 128 256).surfaceBody s w.val := by
    rw [partition]
    exact first.concat loop
  have memory : p.val.mem = s.mem := by unfold p prepare; rfl
  have dataAt : ZeroMemory p.val "candidate_vadd_12" 262144 := by rw [ZeroMemory, memory]; exact data
  have weightsAt : Coefficients p.val := by rw [Coefficients, MemoryAs, memory]; exact weights
  refine ⟨w.val, pin all source, ?_⟩
  intro i live
  let pos : TileIndex [128, 256] :=
    (⟨i / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have loc : pos.1.val * 256 + pos.2.1.val = i := by dsimp [pos]; omega
  exact loc ▸ word_at rest p.val axes dataAt weightsAt pos

#axiomsClean source
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AdjointMatrix.HeadValues
