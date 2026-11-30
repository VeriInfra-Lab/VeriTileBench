import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateMatrix.HeadValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (keyWord)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open RotaryMachine (machine profile)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := BufferBounds.bounds

private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vadd_8 : RegionName := "candidate_vadd_8"
  let candidate_vto_copy_5 : RegionName := "candidate_vto_copy_5"
  let candidate_vbmm_16 : RegionName := "candidate_vbmm_16"
  triton {
    r113_row = tl.arange($(rows))
    r113_col = tl.arange($(cols))
    r113_lane = tl.arange($(1024))
    for r113_group in range($(1)) {
      r113_left = tl.load($(candidate_vadd_8) + ((((((r113_row[:, None] * $(1024)) + r113_lane[None, :]) / $(1024)) % $(256)) * $(1024)) + (((((r113_row[:, None] * $(1024)) + r113_lane[None, :]) / $(128)) % $(8)) * $(128)) + (((r113_row[:, None] * $(1024)) + r113_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r113_right = tl.load($(candidate_vto_copy_5) + ((((((r113_col[None, :] * $(1024)) + r113_lane[:, None]) / $(128)) % $(8)) * $(65536)) + ((((r113_col[None, :] * $(1024)) + r113_lane[:, None]) % $(128)) * $(256)) + ((((r113_col[None, :] * $(1024)) + r113_lane[:, None]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r113_value = tl.dot(r113_left, r113_right)
      r113_value = r113_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_16) + ((r113_group * $(65536)) + (r113_row[:, None] * $(256)) + r113_col[None, :]), r113_value)
    }
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 584).take 4

private theorem source : (code 256 256).surfaceBody = chunk := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r113_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r113_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r113_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r113_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (bodyCode rows cols) (s.setReg "r113_group" .nat [] (fun _ => 0)) = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem evaluate_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256)
    (source0 : 262144 ≤ b "candidate_vadd_8") (source1 : 524288 ≤ b "candidate_vto_copy_5") (out : 65536 ≤ b "candidate_vbmm_16") :
    Safety.traceSafeList (model rest) b (bodyCode rows cols) (s.setReg "r113_group" .nat [] (fun _ => 0)) := by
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

private abbrev M (rest : Algebra Word) := profile rest

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 524288 (fun j => bf (if j / 256 % 256 = 0 ∧ j % 256 = 0 then keyWord else plus16))

private theorem zero_product (i : Nat) (sign : Bool) :
    IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign))
      (FP.cast .fp32 .ieeeValue (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))) := by
  split <;> cases sign <;> first
  | exact ⟨Bool.false, by decide +kernel⟩
  | exact ⟨Bool.true, by decide +kernel⟩

private theorem addr_injective :
    Function.Injective (fun i : TileIndex [256, 256] => i.1.val * 256 + i.2.1.val) := by
  intro x y e
  change x.1.val * 256 + x.2.1.val = y.1.val * 256 + y.2.1.val at e
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word_at (rest : Algebra Word) (s : State Word) (axes : Axes 256 256 s)
    (data : ZeroMemory s "candidate_vadd_8" 262144) (weights : Coefficients s)
    (i : TileIndex [256, 256]) :
    (evaluate (M rest) 256 256 s axes).val.mem "candidate_vbmm_16" (i.1.val * 256 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "candidate_vbmm_16" (fun j : TileIndex [256, 256] => j.1.val * 256 + j.2.1.val)
    _ _ i addr_injective]
  try dsimp only
  apply GradientZeroWords.bf16_dot (M rest)
  intro j
  let a := ((((((i.1.val * (1024)) + j.val) / (1024)) % (256)) * (1024)) + (((((i.1.val * (1024)) + j.val) / (128)) % (8)) * (128)) + (((i.1.val * (1024)) + j.val) % (128)))
  let b := ((((((i.2.1.val * (1024)) + j.val) / (128)) % (8)) * (65536)) + ((((i.2.1.val * (1024)) + j.val) % (128)) * (256)) + ((((i.2.1.val * (1024)) + j.val) / (1024)) % (256)) + (32768))
  obtain ⟨sign, aw⟩ := data a (by dsimp [a]; omega)
  have bw := weights b (by dsimp [b]; omega)
  change IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vadd_8" a).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" b).read .bf16).bf))
  rw [aw, bw]
  simp only [read_bf]
  exact zero_product b sign

attribute [local irreducible] prepare evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : ZeroMemory s "candidate_vadd_8" 262144) (weights : Coefficients s) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vbmm_16" 65536 (fun _ => bf plus16) := by
  let p := prepare (M rest) 256 256 s
  let axes := axes_ready (M rest) 256 256 s
  let w := evaluate (M rest) 256 256 p.val axes
  have first : Trace (machine rest) limits (axesCode 256 256) s p.val :=
    ⟨p.property, prepare_safe (M rest) 256 256 s limits⟩
  have second : Trace (machine rest) limits (bodyCode 256 256) (p.val.setReg "r113_group" .nat [] (fun _ => 0)) w.val :=
    ⟨w.property, evaluate_safe (M rest) 256 256 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have loop := single_loop (machine rest) limits "r113_group" _ _ _ second
  have all : Trace (machine rest) limits (code 256 256).surfaceBody s w.val := by
    rw [partition]
    exact first.concat loop
  have memory : p.val.mem = s.mem := by unfold p prepare; rfl
  have dataAt : ZeroMemory p.val "candidate_vadd_8" 262144 := by rw [ZeroMemory, memory]; exact data
  have weightsAt : Coefficients p.val := by rw [Coefficients, MemoryAs, memory]; exact weights
  refine ⟨w.val, pin all source, ?_⟩
  intro i live
  let pos : TileIndex [256, 256] :=
    (⟨i / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have loc : pos.1.val * 256 + pos.2.1.val = i := by dsimp [pos]; omega
  exact loc ▸ word_at rest p.val axes dataAt weightsAt pos

#axiomsClean source
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateMatrix.HeadValues
