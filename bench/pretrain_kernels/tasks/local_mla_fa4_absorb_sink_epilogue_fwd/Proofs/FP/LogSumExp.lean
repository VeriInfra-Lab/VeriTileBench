import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogSumExp
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32 softmaxValue)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (scores output : RegionName) : ComputeKernel :=
  let candidate_vmasked_fill_2_ptr := scores
  let candidate_vlogsumexp_ptr := output
  triton {
    r67_z = tl.arange($(rows))
    r67_lane = tl.arange($(128))
    r67_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r67_z[:, None] / $(128)) % $(8)) * $(16384)) + ((r67_z[:, None] % $(128)) * $(128)) + (r67_lane[None, :] % $(128))), dtype=tl.float32)
    r67_maximum = tl.max(r67_row_values, axis=1, keep_dims=true)
    r67_weights = tl.exp(r67_row_values - r67_maximum)
    r67_total = tl.sum(r67_weights, axis=1)
    r67_maximum = tl.max(r67_row_values, axis=1)
    r67_value = r67_maximum + tl.log(r67_total)
    r67_value = r67_value.to(tl.float32)
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(candidate_vlogsumexp_ptr) + r67_z, r67_value)
  }

theorem code_exact :
    (code 1024 "candidate_vmasked_fill_2" "candidate_vlogsumexp").surfaceBody = ((Kernels.candidate.surfaceBody.drop 353).take 11) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (scores output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (code rows scores output).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (scores output : RegionName) (s : State Word) (b : RegionName→Nat)
    (read0 : 131072≤b scores) (out : rows≤b output) :
    Safety.traceSafeList (model rest) b (code rows scores output).surfaceBody s := by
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

theorem frame (rest : Algebra Word) (rows : Nat) (scores output : RegionName) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠output ∨ rows ≤ i) :
    (evaluate rest rows scores output s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows output _ _ r i outside

#axiomsClean code_exact
#axiomsClean safe
#axiomsClean frame

/-- The epilogue reads one log-sum-exp value per head at the observed query. -/
theorem first_row_words (rest : Algebra Word) (rows : Nat) (scores output : RegionName) (s : State Word)
    (input : MemoryAs s scores 131072 (fun i => fp (newCausalWord i)))
    (group : Fin 8) (inside : group.val * 128 < rows) :
    (evaluate (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive (EpilogueWords.with_log_and_exp rest)) rows scores output s).val.mem
      output (group.val * 128) = fp VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore := by
  let i := group.val * 128
  let values : Values Word .real [rows,128] := fun lane =>
    (s.mem scores
      (lane.1.val / 128 % 8 * 16384 + lane.1.val % 128 * 128 + lane.2.1.val % 128)).read .real
  have reads (lane : Fin 128) :
      values (⟨i,inside⟩,lane,PUnit.unit) = store32 (CausalProbability.score 0 lane) := by
    have glt := group.isLt
    have llt := lane.isLt
    have normalized : i / 128 % 8 * 16384 + i % 128 * 128 + lane.val % 128 =
        group.val * 16384 + lane.val := by
      dsimp only [i]
      omega
    change (s.mem scores _).read .real = _
    rw [normalized, input _ (by omega), read_fp]
    have cell := CausalProbability.score_at group (0 : Fin 128) lane
    simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using congrArg store32 cell
  change (evaluate (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive (EpilogueWords.with_log_and_exp rest)) rows scores output s).val.mem
    output i = _
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows output _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  exact congrArg (Cell.mk .real) (EpilogueWords.first_row_lse rest values ⟨i,inside⟩ reads)

#axiomsClean first_row_words

private def secondNames : Renaming :=
  ⟨(List.formPerm (["r67_z", "r83_z"] : List RegName))
      |>.trans (List.formPerm (["r67_lane", "r83_lane"] : List RegName))
      |>.trans (List.formPerm (["r67_row_values", "r83_row_values"] : List RegName))
      |>.trans (List.formPerm (["r67_maximum", "r83_maximum"] : List RegName))
      |>.trans (List.formPerm (["r67_weights", "r83_weights"] : List RegName))
      |>.trans (List.formPerm (["r67_total", "r83_total"] : List RegName))
      |>.trans (List.formPerm (["r67_value", "r83_value"] : List RegName)),
    Equiv.refl RegionName⟩

private theorem second_source :
    ProgramCorrespondence secondNames
      (code 1024 "candidate_vmasked_fill_3" "candidate_vlogsumexp_1").surfaceBody
      ((Kernels.candidate.surfaceBody.drop 447).take 11) := by
  prove_reduction_correspondence

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)

attribute [local irreducible] evaluate in
theorem first (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)))
    (readFits : 131072 ≤ limits "candidate_vmasked_fill_2")
    (writeFits : 1024 ≤ limits "candidate_vlogsumexp") :
    ∃ t, Trace (EpilogueWords.backend rest) limits ((Kernels.candidate.surfaceBody.drop 353).take 11) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vlogsumexp" (g.val * 128) =
        fp VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore) := by
  let t := evaluate (primitive rest) 1024 "candidate_vmasked_fill_2" "candidate_vlogsumexp" s
  have ran : Trace (EpilogueWords.backend rest) limits
      (code 1024 "candidate_vmasked_fill_2" "candidate_vlogsumexp").surfaceBody s t.val :=
    ⟨t.property, safe (primitive rest) 1024 _ _ s limits readFits writeFits⟩
  have exactRun := Eq.mp (congrArg (fun code => Trace (EpilogueWords.backend rest) limits code s t.val) code_exact) ran
  exact ⟨t.val, exactRun, fun g => first_row_words rest 1024 _ _ s score g (by
    have inside := g.isLt
    omega)⟩

attribute [local irreducible] evaluate in
theorem second (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (readFits : 131072 ≤ limits "candidate_vmasked_fill_3")
    (writeFits : 1024 ≤ limits "candidate_vlogsumexp_1") :
    ∃ t, Trace (EpilogueWords.backend rest) limits ((Kernels.candidate.surfaceBody.drop 447).take 11) s t := by
  let source := relabel secondNames.symm s
  let t := evaluate (primitive rest) 1024 "candidate_vmasked_fill_3" "candidate_vlogsumexp_1" source
  have verified := safe (primitive rest) 1024 "candidate_vmasked_fill_3" "candidate_vlogsumexp_1" source
    (sourceBounds secondNames limits) readFits writeFits
  exact ⟨relabel secondNames t.val, second_source.transfer_trace (EpilogueWords.backend rest) limits s t.val
    t.property verified⟩

#axiomsClean first
#axiomsClean second

#axiomsClean evaluate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogSumExp
