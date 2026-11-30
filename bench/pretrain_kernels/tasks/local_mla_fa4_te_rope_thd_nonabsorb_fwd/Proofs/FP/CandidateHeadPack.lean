import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadData
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadPack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateHeadData (FirstHeads)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := BufferBounds.bounds

structure Packed (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem r (g.val * 9216) = fp (FP.cast .fp32 .ieeeValue (headLane side Bool.true))
  later : ∀ (g : Fin 8) (j : Fin 192), j.val ≠ 0 →
    ∃ sign : Bool, s.mem r (g.val * 9216 + j.val) = fp (FP.Value.zero .fp32 sign)

private theorem output_index (g : Fin 8) (j : Fin 192) :
    let i := g.val * 9216 + j.val
    i / 192 % 48 * 1536 + i / 9216 % 8 * 192 + i % 192 = g.val * 192 + j.val := by
  have gh := g.isLt
  have jh := j.isLt
  dsimp
  omega

#axiomsClean output_index

namespace Query

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r64_z = tl.arange($(rows))
    r64_value = tl.load($(candidate_vcat_7_ptr) + ((((r64_z / $(192)) % $(48)) * $(1536)) + (((r64_z / $(9216)) % $(8)) * $(192)) + (r64_z % $(192))), dtype=tl.bfloat16)
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(rows)])
    tl.store($(candidate_vto_copy_28_ptr) + r64_z, r64_value)
  }

theorem source (shifted : Bool) :
    (code 73728).surfaceBody = ((SourceLayout.candidateBody shifted).drop 329).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 196608≤b "candidate_vcat_7") (fit : rows≤73728) (out : rows≤b "candidate_vto_copy_28") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_28" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_28" _ _ r i outside


private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 73728 ≤ rows)
    (g : Fin 8) (j : Fin 192) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_7" (g.val * 192 + j.val) = bf w) :
    (evaluate M rows s).val.mem "candidate_vto_copy_28" (g.val * 9216 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_28" _ _ _ (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [output_index, input, read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 73728 ≤ rows)
    (input : FirstHeads s "candidate_vcat_7" Bool.true) :
    Packed (evaluate M rows s).val "candidate_vto_copy_28" Bool.true := by
  constructor
  · intro g
    simpa only [Fin.val_zero, Nat.add_zero] using
      loaded M rows s fit g 0 (headLane Bool.true Bool.true) (by simpa only [Nat.add_zero] using input.first g)
  · intro g j other
    obtain ⟨sign, h⟩ := input.later g j other
    have widened := loaded M rows s fit g j _ h
    obtain ⟨w, hw⟩ := ZeroWords.widen (show ZeroWords.IsZero (FP.Value.zero .bf16 sign) from ⟨sign,rfl⟩)
    exact ⟨w, widened.trans (congrArg fp hw)⟩

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : FirstHeads s "candidate_vcat_7" Bool.true) :
    ∃ t, Trace (model M) bounds ((SourceLayout.candidateBody shifted).drop 329 |>.take 5) s t ∧
      Packed t "candidate_vto_copy_28" Bool.true := by
  let packed := evaluate M 73728 s
  have ran : Trace (model M) bounds (code 73728).surfaceBody s packed.val :=
    ⟨packed.property, safe M 73728 s bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨packed.val, pin ran (source shifted), readback M 73728 s (by decide) input⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean loaded
#axiomsClean readback
#axiomsClean execute

end Query

namespace Key

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_8_ptr : RegionName := "candidate_vcat_8"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  triton {
    r65_z = tl.arange($(rows))
    r65_value = tl.load($(candidate_vcat_8_ptr) + ((((r65_z / $(192)) % $(48)) * $(1536)) + (((r65_z / $(9216)) % $(8)) * $(192)) + (r65_z % $(192))), dtype=tl.bfloat16)
    r65_value = r65_value.to(tl.float32)
    r65_value = tl.broadcast_to(r65_value, [$(rows)])
    tl.store($(candidate_vto_copy_29_ptr) + r65_z, r65_value)
  }

theorem source (shifted : Bool) :
    (code 73728).surfaceBody = ((SourceLayout.candidateBody shifted).drop 334).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 196608≤b "candidate_vcat_8") (fit : rows≤73728) (out : rows≤b "candidate_vto_copy_29") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_29" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_29" _ _ r i outside


private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 73728 ≤ rows)
    (g : Fin 8) (j : Fin 192) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_8" (g.val * 192 + j.val) = bf w) :
    (evaluate M rows s).val.mem "candidate_vto_copy_29" (g.val * 9216 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_29" _ _ _ (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [output_index, input, read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 73728 ≤ rows)
    (input : FirstHeads s "candidate_vcat_8" Bool.false) :
    Packed (evaluate M rows s).val "candidate_vto_copy_29" Bool.false := by
  constructor
  · intro g
    simpa only [Fin.val_zero, Nat.add_zero] using
      loaded M rows s fit g 0 (headLane Bool.false Bool.true) (by simpa only [Nat.add_zero] using input.first g)
  · intro g j other
    obtain ⟨sign, h⟩ := input.later g j other
    have widened := loaded M rows s fit g j _ h
    obtain ⟨w, hw⟩ := ZeroWords.widen (show ZeroWords.IsZero (FP.Value.zero .bf16 sign) from ⟨sign,rfl⟩)
    exact ⟨w, widened.trans (congrArg fp hw)⟩

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : FirstHeads s "candidate_vcat_8" Bool.false) :
    ∃ t, Trace (model M) bounds ((SourceLayout.candidateBody shifted).drop 334 |>.take 5) s t ∧
      Packed t "candidate_vto_copy_29" Bool.false := by
  let packed := evaluate M 73728 s
  have ran : Trace (model M) bounds (code 73728).surfaceBody s packed.val :=
    ⟨packed.property, safe M 73728 s bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨packed.val, pin ran (source shifted), readback M 73728 s (by decide) input⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean loaded
#axiomsClean readback
#axiomsClean execute

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadPack
