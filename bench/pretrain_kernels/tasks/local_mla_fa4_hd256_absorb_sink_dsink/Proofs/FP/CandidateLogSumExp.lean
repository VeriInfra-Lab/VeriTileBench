import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidatePackedLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogWord
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore projectionRest)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp read_fp sum_fp32 sum_real max_fp32 max_real canonical_fp32_load
    elementary model witnessRest exact_exps)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
  (activeCount active_count_le active_count_pos countWord)

noncomputable section

private abbrev scoreValue := scaledHDScore
open local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateRowWords (logit)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog encode log_count)
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)

def input : Sequence → RegionName
  | .first => "candidate_vcat_7"
  | .second => "candidate_vcat_8"

def output : Sequence → RegionName
  | .first => "candidate_vlogsumexp_2"
  | .second => "candidate_vlogsumexp_3"

def offset : Sequence → Nat
  | .first => 358
  | .second => 435

abbrev backend (rest : Algebra Word) := ReferenceExecution.arithmetic (withLog rest)

private abbrev numerical (rest : Algebra Word) :=
  projectionRest (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
    (withBf16Sums (withKeyWidth (withLog rest))))

private theorem peak (row : Fin 128) :
    (List.finRange 129).foldl (fun a lane => maximum32 a (logit row lane)) negativeInfinity =
      scaledHDScore := by
  have first : maximum32 negativeInfinity (logit row 0) = scaledHDScore := by
    change maximum32 negativeInfinity (if (0 : Nat) ≤ row.val then scaledHDScore else negativeInfinity) = _
    rw [if_pos (Nat.zero_le _)]
    decide +kernel
  rw [List.finRange_succ, List.foldl_cons, first]
  exact foldl_fixed _ _ _ (fun lane _ => by unfold logit; split <;> decide +kernel)

private theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) (lane : Fin 129) :
    unnormalized (elementary (witnessRest rest)) p (logit row lane) scaledHDScore =
      store32 (local_mla_fa4_absorb_sink_dsink.CandidateRowWords.weight row lane) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (logit row lane) scaledHDScore)) = _
  unfold logit local_mla_fa4_absorb_sink_dsink.CandidateRowWords.weight
  by_cases active : lane.val ≤ row.val
  · rw [if_pos active, if_pos active,
      show FP.sub .ieeeValue scaledHDScore scaledHDScore = zero32 by decide +kernel]
    exact (exact_exps rest p).1
  · rw [if_neg active, if_neg active,
      show FP.sub .ieeeValue negativeInfinity scaledHDScore = negativeInfinity by decide +kernel]
    exact (exact_exps rest p).2.1

private theorem total (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) :
    (List.finRange 129).foldl (fun a lane => FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (logit row lane) scaledHDScore).f32) zero32 =
        countWord (activeCount row) := by
  have shared := local_mla_fa4_absorb_sink_dsink.CandidateRowWords.total rest p row
  simpa only [numerator, local_mla_fa4_absorb_sink_dsink.CandidateRowWords.numerator, store32] using shared

private def code (rows : Nat) (seq : Sequence) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := input .first
  let candidate_vcat_8_ptr : RegionName := input .second
  let candidate_vlogsumexp_2_ptr : RegionName := output .first
  let candidate_vlogsumexp_3_ptr : RegionName := output .second
  match seq with
  | .first => triton {
      r69_z = tl.arange($(rows))
      r69_lane = tl.arange($(129))
      r69_row_values = tl.load($(candidate_vcat_7_ptr) + ((((r69_z[:, None] / $(128)) % $(8)) * $(16512)) + ((r69_z[:, None] % $(128)) * $(129)) + (r69_lane[None, :] % $(129))), dtype=tl.float32)
      r69_maximum = tl.max(r69_row_values, axis=1, keep_dims=true)
      r69_weights = tl.exp(r69_row_values - r69_maximum)
      r69_total = tl.sum(r69_weights, axis=1)
      r69_maximum = tl.max(r69_row_values, axis=1)
      r69_value = r69_maximum + tl.log(r69_total)
      r69_value = r69_value.to(tl.float32)
      r69_value = tl.broadcast_to(r69_value, [$(rows)])
      tl.store($(candidate_vlogsumexp_2_ptr) + r69_z, r69_value)
    }
  | .second => triton {
      r83_z = tl.arange($(rows))
      r83_lane = tl.arange($(129))
      r83_row_values = tl.load($(candidate_vcat_8_ptr) + ((((r83_z[:, None] / $(128)) % $(8)) * $(16512)) + ((r83_z[:, None] % $(128)) * $(129)) + (r83_lane[None, :] % $(129))), dtype=tl.float32)
      r83_maximum = tl.max(r83_row_values, axis=1, keep_dims=true)
      r83_weights = tl.exp(r83_row_values - r83_maximum)
      r83_total = tl.sum(r83_weights, axis=1)
      r83_maximum = tl.max(r83_row_values, axis=1)
      r83_value = r83_maximum + tl.log(r83_total)
      r83_value = r83_value.to(tl.float32)
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(candidate_vlogsumexp_3_ptr) + r83_z, r83_value)
    }

private theorem at_source (seq : Sequence) :
    (code 1024 seq).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset seq)).take 11 := by
  cases seq <;> rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word) :
    {t : State Word // run (backend rest) (code rows seq).surfaceBody s = some t} := by
  cases seq <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, input, output, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
       Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
       TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
       TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word)
    (capacity : RegionName → Nat) (readable : 132096 ≤ capacity (input seq))
    (writable : rows ≤ capacity (output seq)) :
    Safety.traceSafeList (backend rest) capacity (code rows seq).surfaceBody s := by
  cases seq <;> simp only [input, output] at readable writable
  all_goals
    simp [code, input, output, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      try intro i
      try intro j
      try have a := i.isLt
      try have b := j.isLt
      first | exact i.isLt.trans_le writable | exact Nat.lt_of_lt_of_le (by omega) readable

private def address (i j : Nat) := i / 128 % 8 * 16512 + i % 128 * 129 + j % 129

private def rowValues (rows : Nat) (source : RegionName) (s : State Word) :
    Values Word .real [rows, 129] :=
  fun j => (s.mem source (address j.1.val j.2.1.val)).read .real

private abbrev precision := some ComputeDType.fp32

private def rowResult (rest : Algebra Word) {rows : Nat} (xs : Values Word .real [rows, 129]) (i : Fin rows) :
    Word :=
  let M := backend rest
  let maxima := M.reduceMax precision 1 Bool.true xs
  let weights := M.unary precision .exp ∘ bop (M.binary precision .real .sub) (.consSame (.consR .nil)) xs maxima
  M.cast precision .real .real (M.binary precision .real .add
    (M.reduceMax precision 1 Bool.false xs (i, PUnit.unit))
    (M.unary precision .log (M.reduceSum precision 1 Bool.false weights (i, PUnit.unit))))

private theorem readback (rest : Algebra Word) (rows : Nat) (seq : Sequence) (s : State Word) (i : Fin rows) :
    (evaluate rest rows seq s).val.mem (output seq) i.val =
      Cell.mk .real (rowResult rest (rowValues rows (input seq) s) i) := by
  cases seq <;> simp only [evaluate, input, output]
  · rw [dense_at rows "candidate_vlogsumexp_2" _ _ _ i.isLt]
    rfl
  · rw [dense_at rows "candidate_vlogsumexp_3" _ _ _ i.isLt]
    rfl

def logSumExp (causal : Fin 128) : FP.Value .fp32 :=
  FP.add .ieeeValue scoreValue (encode (Real.log (activeCount causal : ℝ)))

private theorem row_value (rest : Algebra Word) {rows : Nat} (xs : Values Word .real [rows, 129])
    (i : Fin rows) (causal : Fin 128)
    (reads : ∀ j : Fin 129, xs (i, j, PUnit.unit) = store32 (logit causal j)) :
    rowResult rest xs i = store32 (logSumExp causal) := by
  let M := backend rest
  have peak :
      (List.finRange 129).foldl (fun a j => maximum32 a (xs (i, j, PUnit.unit)).f32)
        negativeInfinity = scoreValue := by
    simpa only [reads, store32] using peak causal
  have flat : M.reduceMax precision 1 Bool.false xs (i, PUnit.unit) = store32 scoreValue :=
    congrArg store32 peak
  have kept : M.reduceMax precision 1 Bool.true xs (i, (0 : Fin 1), PUnit.unit) = store32 scoreValue :=
    congrArg store32 peak
  let weights : Values Word .real [rows, 129] :=
    M.unary precision .exp ∘ bop (M.binary precision .real .sub) (.consSame (.consR .nil)) xs
      (M.reduceMax precision 1 Bool.true xs)
  have numerator (j : Fin 129) :
      weights (i, j, PUnit.unit) =
        unnormalized (elementary (witnessRest (numerical rest))) precision
          (logit causal j) scoreValue := by
    change M.unary precision .exp (M.binary precision .real .sub (xs (i, j, PUnit.unit))
      (M.reduceMax precision 1 Bool.true xs (i, (0 : Fin 1), PUnit.unit))) = _
    rw [reads, kept]
    rfl
  have total : M.reduceSum precision 1 Bool.false weights (i, PUnit.unit) = store32 (countWord (activeCount causal)) := by
    change store32 ((List.finRange 129).foldl (fun a j => FP.add .ieeeValue a (weights (i, j, PUnit.unit)).f32)
      zero32) = _
    simp only [numerator]
    exact congrArg store32 (total (numerical rest) precision causal)
  change M.cast precision .real .real (M.binary precision .real .add
    (M.reduceMax precision 1 Bool.false xs (i, PUnit.unit))
    (M.unary precision .log (M.reduceSum precision 1 Bool.false weights (i, PUnit.unit)))) = _
  rw [flat, total]
  have log := log_count rest precision
    ⟨activeCount causal, Nat.lt_succ_of_le (active_count_le causal)⟩ (active_count_pos causal)
  change store32 (FP.add .ieeeValue scoreValue
    ((withLog rest).unary precision .log (store32 (countWord (activeCount causal)))).f32) = _
  rw [log]
  rfl

private theorem numeric_read (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (logits : MemoryAs s (input seq) 132096 CandidatePackedLogits.logitCell)
    (i : Fin 1024) :
    (evaluate rest 1024 seq s).val.mem (output seq) i.val =
      fp (logSumExp ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩) := by
  let causal : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have reads (j : Fin 129) : rowValues 1024 (input seq) s (i, j, PUnit.unit) =
      store32 (logit causal j) := by
    change (s.mem (input seq) (address i.val j.val)).read .real = _
    have hj := j.isLt
    have row : local_mla_fa4_absorb_sink_dsink.CandidateNormalization.causalRow (address i.val j.val) = causal := by
      apply Fin.ext
      simp only [local_mla_fa4_absorb_sink_dsink.CandidateNormalization.causalRow, address, causal]
      omega
    have lane : local_mla_fa4_absorb_sink_dsink.CandidateNormalization.causalLane (address i.val j.val) = j := by
      apply Fin.ext
      simp only [local_mla_fa4_absorb_sink_dsink.CandidateNormalization.causalLane, address]
      omega
    rw [logits _ (by unfold address; omega), CandidatePackedLogits.logitCell, row, lane, read_fp]
  rw [readback rest 1024 seq s i, row_value rest _ i causal reads]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem executeWithBounds (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (limits : RegionName → Nat) (readable : 132096 ≤ limits (input seq))
    (writable : 1024 ≤ limits (output seq))
    (logits : MemoryAs s (input seq) 132096 CandidatePackedLogits.logitCell) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq)).take 11) s t ∧
      MemoryAs t (output seq) 1024 (fun i => fp (logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)) := by
  let built := evaluate rest 1024 seq s
  have ran : Trace (backend rest) limits (code 1024 seq).surfaceBody s built.val :=
    ⟨built.property, safe rest 1024 seq s limits readable writable⟩
  exact ⟨built.val, (at_source seq) ▸ ran, fun i live => numeric_read rest seq s logits ⟨i, live⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (logits : MemoryAs s (input seq) 132096 CandidatePackedLogits.logitCell) :
    ∃ t, Trace (backend rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop (offset seq)).take 11) s t ∧
      MemoryAs t (output seq) 1024 (fun i => fp (logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)) :=
  executeWithBounds rest seq s WitnessInput.bounds (by cases seq <;> decide +kernel)
    (by cases seq <;> decide +kernel) logits

#axiomsClean at_source
#axiomsClean safe
#axiomsClean readback
#axiomsClean row_value
#axiomsClean executeWithBounds
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp
