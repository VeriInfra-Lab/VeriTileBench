import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CausalMask

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def maskCode (rows : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.where((r18_z % $(128)) >= ((r18_z / $(128)) % $(128)) + $(1), true, false)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vtriu_ptr) + r18_z, r18_value)
  }

theorem mask_source :
    (maskCode 16384).surfaceBody =
      (Kernels.original.surfaceBody.drop 90).take 4 := rfl

def maskRun (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (maskCode rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [maskCode,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem maskSafe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤16384) (out : rows≤b "vtriu") :
    Safety.traceSafeList (model rest) b (maskCode rows).surfaceBody s := by
  simp [maskCode,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out

theorem maskFrame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vtriu" ∨ rows ≤ i) :
    (maskRun rest rows s).val.mem r i=s.mem r i := by
  simp only [maskRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vtriu" _ _ r i outside

#axiomsClean mask_source
#axiomsClean maskSafe
#axiomsClean maskFrame

theorem maskWords (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤16384)
 :
    MemoryAs (maskRun rest rows s).val "vtriu" rows (fun a=>predicate (causalOff a)) := by
  intro i inside
  simp only [maskRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "vtriu" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change predicate (if ((i / 128) % 128 + 1 ≤ i % 128) then Bool.true else Bool.false)=_
  unfold causalOff
  by_cases off : (i / 128) % 128 + 1 ≤ i % 128
  · rw [if_pos off]
    have on : ((i/128%128 : Nat) : Int)<((i%128 : Nat) : Int) := by omega
    rw [decide_eq_true on]
  · rw [if_neg off]
    have on : ¬ (((i/128%128 : Nat) : Int)<((i%128 : Nat) : Int)) := by omega
    rw [decide_eq_false on]

#axiomsClean maskWords

def logitsCode (rows : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  let vmasked_fill_ptr : RegionName := "vmasked_fill"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.where(tl.load($(vtriu_ptr) + ((((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.int1), tl.cast(-338953138925153547590470800371487866880.0, tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vmasked_fill_ptr) + r19_z, r19_value)
  }

theorem logits_source :
    (logitsCode 32768).surfaceBody =
      (Kernels.original.surfaceBody.drop 94).take 5 := rfl

def logitsRun (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (logitsCode rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [logitsCode,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem logitsSafe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 16384≤b "vtriu") (fit : rows≤32768) (out : rows≤b "vmasked_fill") :
    Safety.traceSafeList (model rest) b (logitsCode rows).surfaceBody s := by
  simp [logitsCode,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      omega

theorem logitsFrame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill" ∨ rows ≤ i) :
    (logitsRun rest rows s).val.mem r i=s.mem r i := by
  simp only [logitsRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmasked_fill" _ _ r i outside

#axiomsClean logits_source
#axiomsClean logitsSafe
#axiomsClean logitsFrame

theorem logitsWords (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤32768)
    (in0 : MemoryAs s "vtriu" 16384 (fun a=>predicate (causalOff a))) :
    MemoryAs (logitsRun rest rows s).val "vmasked_fill" rows (fun a=>bf (oldCausalWord a)) := by
  intro i inside
  simp only [logitsRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "vmasked_fill" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have masked : i/128%128*128+i%128<16384 := by omega
  simp only [in0 _ masked,read_predicate,causal_wrap]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.1,(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  unfold oldCausalWord
  cases causalOff i
  · have narrow : (model rest).cast none .real .bf16 (store32 zero32)=store16 plus16 :=
      (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary rest) none zero32).trans (congrArg store16 strict_zero.2.2.2.2.2.2.1)
    simp only [Bool.false_eq_true,if_false,narrow]
    rfl
  · rfl

#axiomsClean logitsWords


/-- Execute the checked-in causal mask and its BF16 logit conversion. -/
theorem run_causal_mask (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (maskFits : 16384 ≤ b "vtriu") (logitsFit : 32768 ≤ b "vmasked_fill") :
    ∃ t, Trace (SinkPreparation.model rest) b ((Kernels.original.surfaceBody.drop 90).take 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      ∀ (r : RegionName) i, r ≠ "vtriu" → r ≠ "vmasked_fill" → t.mem r i = s.mem r i := by
  let selected := VeriTile.Triton.FP.HD256NonAbsorbScore.projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let masked := maskRun selected 16384 s
  let logits := logitsRun selected 32768 masked.val
  have first : Trace (SinkPreparation.model rest) b (maskCode 16384).surfaceBody s masked.val :=
    ⟨masked.property, maskSafe selected 16384 s b (Nat.le_refl _) maskFits⟩
  have second : Trace (SinkPreparation.model rest) b (logitsCode 32768).surfaceBody masked.val logits.val :=
    ⟨logits.property, logitsSafe selected 32768 masked.val b maskFits (Nat.le_refl _) logitsFit⟩
  refine ⟨logits.val, ?_, ?_, ?_⟩
  · change Trace (SinkPreparation.model rest) b
      ((Kernels.original.surfaceBody.drop 90).take (4 + 5)) s logits.val
    rw [List.take_add, List.drop_drop, ← mask_source, ← logits_source]
    exact first.concat second
  · exact logitsWords selected 32768 masked.val (Nat.le_refl _)
      (maskWords selected 16384 s (Nat.le_refl _))
  · intro r i outsideMask outsideLogits
    exact (logitsFrame selected 32768 masked.val r i (Or.inl outsideLogits)).trans
      (maskFrame selected 16384 s r i (Or.inl outsideMask))

#axiomsClean run_causal_mask

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CausalMask
