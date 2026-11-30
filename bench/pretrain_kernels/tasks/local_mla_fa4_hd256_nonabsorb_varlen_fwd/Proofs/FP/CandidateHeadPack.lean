import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateHeadPack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateConcat (FirstHeads)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := ProjectionPrefix.bounds

structure Packed (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem r (g.val * 12288) = fp (FP.cast .fp32 .ieeeValue (headLane side Bool.true))
  later : ∀ (g : Fin 8) (j : Fin 256), j.val ≠ 0 →
    ∃ sign : Bool, s.mem r (g.val * 12288 + j.val) = fp (FP.Value.zero .fp32 sign)

private theorem output_index (g : Fin 8) (j : Fin 256) :
    let i := g.val * 12288 + j.val
    i / 256 % 48 * 2048 + i / 12288 % 8 * 256 + i % 256 = g.val * 256 + j.val := by
  have gh := g.isLt
  have jh := j.isLt
  dsimp
  omega

#axiomsClean output_index

namespace Query

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  triton {
    r66_z = tl.arange($(rows))
    r66_value = tl.load($(candidate_vcat_6_ptr) + ((((r66_z / $(256)) % $(48)) * $(2048)) + (((r66_z / $(12288)) % $(8)) * $(256)) + (r66_z % $(256))), dtype=tl.bfloat16)
    r66_value = r66_value.to(tl.float32)
    r66_value = tl.broadcast_to(r66_value, [$(rows)])
    tl.store($(candidate_vto_copy_22_ptr) + r66_z, r66_value)
  }

theorem source :
    (code 98304).surfaceBody = ((Kernels.candidate.surfaceBody).drop 338).take 5 := by
  rfl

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
    (read0 : 262144≤b "candidate_vcat_6") (fit : rows≤98304) (out : rows≤b "candidate_vto_copy_22") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_22" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_22" _ _ r i outside


private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 98304 ≤ rows)
    (g : Fin 8) (j : Fin 256) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_6" (g.val * 256 + j.val) = bf w) :
    (evaluate M rows s).val.mem "candidate_vto_copy_22" (g.val * 12288 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_22" _ _ _ (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [output_index, input, read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 98304 ≤ rows)
    (input : FirstHeads s "candidate_vcat_6" Bool.true) :
    Packed (evaluate M rows s).val "candidate_vto_copy_22" Bool.true := by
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
theorem execute (M : Algebra Word) (s : State Word)
    (input : FirstHeads s "candidate_vcat_6" Bool.true) :
    ∃ t, Trace (model M) bounds ((Kernels.candidate.surfaceBody).drop 338 |>.take 5) s t ∧
      Packed t "candidate_vto_copy_22" Bool.true := by
  let packed := evaluate M 98304 s
  have ran : Trace (model M) bounds (code 98304).surfaceBody s packed.val :=
    ⟨packed.property, safe M 98304 s bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨packed.val, pin ran (source), readback M 98304 s (by decide) input⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean loaded
#axiomsClean readback
#axiomsClean execute

end Query

namespace Key

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = tl.load($(candidate_vcat_7_ptr) + ((((r67_z / $(256)) % $(48)) * $(2048)) + (((r67_z / $(12288)) % $(8)) * $(256)) + (r67_z % $(256))), dtype=tl.bfloat16)
    r67_value = r67_value.to(tl.float32)
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(candidate_vto_copy_23_ptr) + r67_z, r67_value)
  }

theorem source :
    (code 98304).surfaceBody = ((Kernels.candidate.surfaceBody).drop 343).take 5 := by
  rfl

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
    (read0 : 262144≤b "candidate_vcat_7") (fit : rows≤98304) (out : rows≤b "candidate_vto_copy_23") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_23" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_23" _ _ r i outside


private theorem loaded (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 98304 ≤ rows)
    (g : Fin 8) (j : Fin 256) (w : FP.Value .bf16)
    (input : s.mem "candidate_vcat_7" (g.val * 256 + j.val) = bf w) :
    (evaluate M rows s).val.mem "candidate_vto_copy_23" (g.val * 12288 + j.val) = fp (FP.cast .fp32 .ieeeValue w) := by
  have gh := g.isLt
  have jh := j.isLt
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_23" _ _ _ (by omega)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [output_index, input, read_bf]
  rfl

theorem readback (M : Algebra Word) (rows : Nat) (s : State Word) (fit : 98304 ≤ rows)
    (input : FirstHeads s "candidate_vcat_7" Bool.false) :
    Packed (evaluate M rows s).val "candidate_vto_copy_23" Bool.false := by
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
theorem execute (M : Algebra Word) (s : State Word)
    (input : FirstHeads s "candidate_vcat_7" Bool.false) :
    ∃ t, Trace (model M) bounds ((Kernels.candidate.surfaceBody).drop 343 |>.take 5) s t ∧
      Packed t "candidate_vto_copy_23" Bool.false := by
  let packed := evaluate M 98304 s
  have ran : Trace (model M) bounds (code 98304).surfaceBody s packed.val :=
    ⟨packed.property, safe M 98304 s bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨packed.val, pin ran (source), readback M 98304 s (by decide) input⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean loaded
#axiomsClean readback
#axiomsClean execute

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateHeadPack
