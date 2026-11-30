import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.AdjointMatrix.InputFromKey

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
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := BufferBounds.bounds

private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vcat_10 : RegionName := "candidate_vcat_10"
  let candidate_vto_copy_3 : RegionName := "candidate_vto_copy_3"
  let candidate_vmm_5 : RegionName := "candidate_vmm_5"
  triton {
    r183_row = tl.arange($(rows))
    r183_col = tl.arange($(cols))
    r183_lane = tl.arange($(320))
    r183_left = tl.load($(candidate_vcat_10) + ((((((r183_row[:, None] * $(320)) + r183_lane[None, :]) / $(320)) % $(128)) * $(320)) + (((r183_row[:, None] * $(320)) + r183_lane[None, :]) % $(320))), dtype=tl.bfloat16)
    r183_right = tl.load($(candidate_vto_copy_3) + (((r183_lane[:, None] % $(320)) * $(512)) + (r183_col[None, :] % $(512))), dtype=tl.bfloat16)
    r183_value = tl.dot(r183_left, r183_right)
    r183_value = r183_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_5) + ((r183_row[:, None] * $(512)) + r183_col[None, :]), r183_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 935).take 8

private theorem source : (code 128 512).surfaceBody = chunk := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ bodyCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r183_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r183_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [320] "r183_lane"=some (fun i=>i.1.val)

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
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤512)
    (source0 : 40960 ≤ b "candidate_vcat_10") (source1 : 163840 ≤ b "candidate_vto_copy_3") (out : 65536 ≤ b "candidate_vmm_5") :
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
  MemoryAs s "candidate_vto_copy_3" 163840 (fun j => bf (if j / 512 < 256 ∧ j % 512 = 0 then sixteen16 else plus16))

private theorem zero_product (i : Nat) (sign : Bool) :
    IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign))
      (FP.cast .fp32 .ieeeValue (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))) := by
  split <;> cases sign <;> first
  | exact ⟨Bool.false, by decide +kernel⟩
  | exact ⟨Bool.true, by decide +kernel⟩

private theorem addr_injective :
    Function.Injective (fun i : TileIndex [128, 512] => i.1.val * 512 + i.2.1.val) := by
  intro x y e
  change x.1.val * 512 + x.2.1.val = y.1.val * 512 + y.2.1.val at e
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word_at (rest : Algebra Word) (s : State Word) (axes : Axes 128 512 s)
    (data : ZeroMemory s "candidate_vcat_10" 40960) (weights : Coefficients s)
    (i : TileIndex [128, 512]) :
    (evaluate (M rest) 128 512 s axes).val.mem "candidate_vmm_5" (i.1.val * 512 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "candidate_vmm_5" (fun j : TileIndex [128, 512] => j.1.val * 512 + j.2.1.val)
    _ _ i addr_injective]
  try dsimp only
  apply local_mla_fa4_absorb_varlen_dx.GradientZeroWords.bf16_dot (M rest)
  intro j
  let a := ((((((i.1.val * 320) + j.val) / 320) % 128) * 320) + (j.val % 320))
  let b := (((j.val % 320) * 512) + (i.2.1.val % 512))
  obtain ⟨sign, aw⟩ := data a (by dsimp [a]; omega)
  have bw := weights b (by dsimp [b]; omega)
  change IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_10" a).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_3" b).read .bf16).bf))
  rw [aw, bw]
  simp only [read_bf]
  exact zero_product b sign

attribute [local irreducible] prepare evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : ZeroMemory s "candidate_vcat_10" 40960) (weights : Coefficients s) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vmm_5" 65536 (fun _ => bf plus16) := by
  let p := prepare (M rest) 128 512 s
  let axes := axes_ready (M rest) 128 512 s
  let w := evaluate (M rest) 128 512 p.val axes
  have first : Trace (machine rest) limits (axesCode 128 512) s p.val :=
    ⟨p.property, prepare_safe (M rest) 128 512 s limits⟩
  have second : Trace (machine rest) limits (bodyCode 128 512) p.val w.val :=
    ⟨w.property, evaluate_safe (M rest) 128 512 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have all : Trace (machine rest) limits (code 128 512).surfaceBody s w.val := by
    rw [partition]
    exact first.concat second
  have memory : p.val.mem = s.mem := by unfold p prepare; rfl
  have dataAt : ZeroMemory p.val "candidate_vcat_10" 40960 := by rw [ZeroMemory, memory]; exact data
  have weightsAt : Coefficients p.val := by rw [Coefficients, MemoryAs, memory]; exact weights
  refine ⟨w.val, pin all source, ?_⟩
  intro i live
  let pos : TileIndex [128, 512] :=
    (⟨i / 512, by omega⟩, ⟨i % 512, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have loc : pos.1.val * 512 + pos.2.1.val = i := by dsimp [pos]; omega
  exact loc ▸ word_at rest p.val axes dataAt weightsAt pos

#axiomsClean source
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.AdjointMatrix.InputFromKey
