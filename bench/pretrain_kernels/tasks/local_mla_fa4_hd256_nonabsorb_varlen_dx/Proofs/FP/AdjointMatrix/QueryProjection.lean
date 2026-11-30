import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AdjointMatrix.QueryProjection

open local_mla_fa4_absorb_varlen_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open AdjointModel (machine profile)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := WitnessInput.bounds

private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vcat_9 : RegionName := "candidate_vcat_9"
  let candidate_vto_copy_2 : RegionName := "candidate_vto_copy_2"
  let candidate_vmm_6 : RegionName := "candidate_vmm_6"
  triton {
    r184_row = tl.arange($(rows))
    r184_col = tl.arange($(cols))
    r184_lane = tl.arange($(2048))
    r184_left = tl.load($(candidate_vcat_9) + ((((((((((r184_row[:, None] * $(2048)) + r184_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r184_row[:, None] * $(2048)) + r184_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(32768)) + (((((r184_row[:, None] * $(2048)) + r184_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r184_row[:, None] * $(2048)) + r184_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r184_row[:, None] * $(2048)) + r184_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r184_right = tl.load($(candidate_vto_copy_2) + (((r184_lane[:, None] % $(2048)) * $(256)) + (r184_col[None, :] % $(256))), dtype=tl.bfloat16)
    r184_value = tl.dot(r184_left, r184_right)
    r184_value = r184_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_6) + ((r184_row[:, None] * $(256)) + r184_col[None, :]), r184_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 943).take 8

private theorem source : (code 128 256).surfaceBody = chunk := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ bodyCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r184_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r184_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r184_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256)
    (source0 : 262144 ≤ b "candidate_vcat_9") (source1 : 524288 ≤ b "candidate_vto_copy_2") (out : 32768 ≤ b "candidate_vmm_6") :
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

private abbrev M (rest : Algebra Word) := primitive (withLog (profile rest))

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_2" 524288 (fun j => bf (if j / 256 % 256 = 0 ∧ j % 256 = 0 then queryWord else plus16))

private theorem zero_product (i : Nat) (sign : Bool) :
    IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign))
      (FP.cast .fp32 .ieeeValue (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))) := by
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
    (data : ZeroMemory s "candidate_vcat_9" 262144) (weights : Coefficients s)
    (i : TileIndex [128, 256]) :
    (evaluate (M rest) 128 256 s axes).val.mem "candidate_vmm_6" (i.1.val * 256 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "candidate_vmm_6" (fun j : TileIndex [128, 256] => j.1.val * 256 + j.2.1.val)
    _ _ i addr_injective]
  try dsimp only
  apply GradientZeroWords.bf16_dot (M rest)
  intro j
  let a := ((((((((((i.1.val * 2048) + j.val) / 2048) % 128) * 2048) + (j.val % 2048)) / 256) % 8) * 32768) + (((((i.1.val * 2048) + j.val) / 2048) % 128) * 256) + (((((((i.1.val * 2048) + j.val) / 2048) % 128) * 2048) + (j.val % 2048)) % 256))
  let b := (((j.val % 2048) * 256) + (i.2.1.val % 256))
  obtain ⟨sign, aw⟩ := data a (by dsimp [a]; omega)
  have bw := weights b (by dsimp [b]; omega)
  change IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_9" a).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_2" b).read .bf16).bf))
  rw [aw, bw]
  simp only [read_bf]
  exact zero_product b sign

attribute [local irreducible] prepare evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : ZeroMemory s "candidate_vcat_9" 262144) (weights : Coefficients s) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vmm_6" 32768 (fun _ => bf plus16) := by
  let p := prepare (M rest) 128 256 s
  let axes := axes_ready (M rest) 128 256 s
  let w := evaluate (M rest) 128 256 p.val axes
  have first : Trace (machine rest) limits (axesCode 128 256) s p.val :=
    ⟨p.property, prepare_safe (M rest) 128 256 s limits⟩
  have second : Trace (machine rest) limits (bodyCode 128 256) p.val w.val :=
    ⟨w.property, evaluate_safe (M rest) 128 256 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have all : Trace (machine rest) limits (code 128 256).surfaceBody s w.val := by
    rw [partition]
    exact first.concat second
  have memory : p.val.mem = s.mem := by unfold p prepare; rfl
  have dataAt : ZeroMemory p.val "candidate_vcat_9" 262144 := by rw [ZeroMemory, memory]; exact data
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AdjointMatrix.QueryProjection
