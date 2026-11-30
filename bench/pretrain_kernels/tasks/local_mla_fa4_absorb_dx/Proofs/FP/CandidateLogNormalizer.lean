import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateLogNormalizer

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (newCausalWord)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp read_fp sum_fp32 sum_real max_fp32 max_real canonical_fp32_load
    elementary witnessRest causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
  (activeCount active_count_le active_count_pos countWord)

noncomputable section

private abbrev scoreValue := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
open CandidateRowWords (logit)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog log_count)
open CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (logSumExp)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)

def input : Sequence → RegionName
  | .first => "candidate_vmasked_fill_4"
  | .second => "candidate_vmasked_fill_5"

def output : Sequence → RegionName
  | .first => "candidate_vlogsumexp_2"
  | .second => "candidate_vlogsumexp_3"

def offset : Sequence → Nat
  | .first => 338
  | .second => 405

private abbrev numerical (rest : Algebra Word) := withKeyWidth (CandidateScores.argument rest)

private def code (rows : Nat) (seq : Sequence) : ComputeKernel :=
  let candidate_vmasked_fill_4_ptr : RegionName := input .first
  let candidate_vmasked_fill_5_ptr : RegionName := input .second
  let candidate_vlogsumexp_2_ptr : RegionName := output .first
  let candidate_vlogsumexp_3_ptr : RegionName := output .second
  match seq with
  | .first => triton {
      r65_z = tl.arange($(rows))
      r65_lane = tl.arange($(128))
      r65_row_values = tl.load($(candidate_vmasked_fill_4_ptr) + ((((r65_z[:, None] / $(128)) % $(8)) * $(16384)) + ((r65_z[:, None] % $(128)) * $(128)) + (r65_lane[None, :] % $(128))), dtype=tl.float32)
      r65_maximum = tl.max(r65_row_values, axis=1, keep_dims=true)
      r65_weights = tl.exp(r65_row_values - r65_maximum)
      r65_total = tl.sum(r65_weights, axis=1)
      r65_maximum = tl.max(r65_row_values, axis=1)
      r65_value = r65_maximum + tl.log(r65_total)
      r65_value = r65_value.to(tl.float32)
      r65_value = tl.broadcast_to(r65_value, [$(rows)])
      tl.store($(candidate_vlogsumexp_2_ptr) + r65_z, r65_value)
    }
  | .second => triton {
      r77_z = tl.arange($(rows))
      r77_lane = tl.arange($(128))
      r77_row_values = tl.load($(candidate_vmasked_fill_5_ptr) + ((((r77_z[:, None] / $(128)) % $(8)) * $(16384)) + ((r77_z[:, None] % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
      r77_maximum = tl.max(r77_row_values, axis=1, keep_dims=true)
      r77_weights = tl.exp(r77_row_values - r77_maximum)
      r77_total = tl.sum(r77_weights, axis=1)
      r77_maximum = tl.max(r77_row_values, axis=1)
      r77_value = r77_maximum + tl.log(r77_total)
      r77_value = r77_value.to(tl.float32)
      r77_value = tl.broadcast_to(r77_value, [$(rows)])
      tl.store($(candidate_vlogsumexp_3_ptr) + r77_z, r77_value)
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
    (capacity : RegionName → Nat) (readable : 131072 ≤ capacity (input seq))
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

private def address (i j : Nat) := i / 128 % 8 * 16384 + i % 128 * 128 + j % 128

private def rowValues (rows : Nat) (source : RegionName) (s : State Word) :
    Values Word .real [rows, 128] :=
  fun j => (s.mem source (address j.1.val j.2.1.val)).read .real

private abbrev precision := some ComputeDType.fp32

private def rowResult (rest : Algebra Word) {rows : Nat} (xs : Values Word .real [rows, 128]) (i : Fin rows) :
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

private theorem row_value (rest : Algebra Word) {rows : Nat} (xs : Values Word .real [rows, 128])
    (i : Fin rows) (causal : Fin 128)
    (reads : ∀ j : Fin 128, xs (i, j, PUnit.unit) = store32 (logit causal j)) :
    rowResult rest xs i = store32 (logSumExp causal) := by
  let M := backend rest
  have peak :
      (List.finRange 128).foldl (fun a j => maximum32 a (xs (i, j, PUnit.unit)).f32)
        negativeInfinity = scoreValue := by
    simpa only [reads, store32] using CandidateRowWords.peak causal
  have flat : M.reduceMax precision 1 Bool.false xs (i, PUnit.unit) = store32 scoreValue :=
    congrArg store32 peak
  have kept : M.reduceMax precision 1 Bool.true xs (i, (0 : Fin 1), PUnit.unit) = store32 scoreValue :=
    congrArg store32 peak
  let weights : Values Word .real [rows, 128] :=
    M.unary precision .exp ∘ bop (M.binary precision .real .sub) (.consSame (.consR .nil)) xs
      (M.reduceMax precision 1 Bool.true xs)
  have numerator (j : Fin 128) :
      weights (i, j, PUnit.unit) =
        unnormalized (elementary (witnessRest (numerical rest))) precision
          (logit causal j) scoreValue := by
    change M.unary precision .exp (M.binary precision .real .sub (xs (i, j, PUnit.unit))
      (M.reduceMax precision 1 Bool.true xs (i, (0 : Fin 1), PUnit.unit))) = _
    rw [reads, kept]
    rfl
  have total : M.reduceSum precision 1 Bool.false weights (i, PUnit.unit) = store32 (countWord (activeCount causal)) := by
    change store32 ((List.finRange 128).foldl (fun a j => FP.add .ieeeValue a (weights (i, j, PUnit.unit)).f32)
      zero32) = _
    simp only [numerator]
    exact congrArg store32 (CandidateRowWords.total (numerical rest) precision causal)
  change M.cast precision .real .real (M.binary precision .real .add
    (M.reduceMax precision 1 Bool.false xs (i, PUnit.unit))
    (M.unary precision .log (M.reduceSum precision 1 Bool.false weights (i, PUnit.unit)))) = _
  rw [flat, total]
  have log := log_count rest precision
    (⟨activeCount causal, Nat.lt_succ_of_le (active_count_le causal)⟩ : Fin 129) (active_count_pos causal)
  change store32 (FP.add .ieeeValue scoreValue
    ((withLog rest).unary precision .log (store32 (countWord (activeCount causal)))).f32) = _
  rw [log]
  rfl

private theorem numeric_read (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (logits : MemoryAs s (input seq) 131072 (fun i => fp (newCausalWord i)))
    (i : Fin 1024) :
    (evaluate rest 1024 seq s).val.mem (output seq) i.val =
      fp (logSumExp ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩) := by
  let causal : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have reads (j : Fin 128) : rowValues 1024 (input seq) s (i, j, PUnit.unit) =
      store32 (logit causal j) := by
    change (s.mem (input seq) (address i.val j.val)).read .real = _
    have hj := j.isLt
    have row : address i.val j.val / 128 % 128 = causal.val := by
      unfold address causal
      dsimp
      omega
    have lane : address i.val j.val % 128 = j.val := by
      unfold address
      omega
    rw [logits _ (by unfold address; omega), read_fp]
    congr 1
    unfold newCausalWord causalOff CandidateRowWords.logit
    rw [row, lane]
    by_cases active : j.val ≤ causal.val
    · have onSide : ¬ (causal.val : Int) < (j.val : Int) := by omega
      simp [onSide, active]
    · have offSide : (causal.val : Int) < (j.val : Int) := by omega
      simp [offSide, active]
  rw [readback rest 1024 seq s i, row_value rest _ i causal reads]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem executeWithBounds (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (limits : RegionName → Nat) (readable : 131072 ≤ limits (input seq))
    (writable : 1024 ≤ limits (output seq))
    (logits : MemoryAs s (input seq) 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset seq)).take 11) s t ∧
      MemoryAs t (output seq) 1024 (lseCell) := by
  let built := evaluate rest 1024 seq s
  have ran : Trace (backend rest) limits (code 1024 seq).surfaceBody s built.val :=
    ⟨built.property, safe rest 1024 seq s limits readable writable⟩
  exact ⟨built.val, (at_source seq) ▸ ran, fun i live => numeric_read rest seq s logits ⟨i, live⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (logits : MemoryAs s (input seq) 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (backend rest) WitnessBounds.bounds ((Kernels.candidate.surfaceBody.drop (offset seq)).take 11) s t ∧
      MemoryAs t (output seq) 1024 (lseCell) :=
  executeWithBounds rest seq s WitnessBounds.bounds (by cases seq <;> decide +kernel)
    (by cases seq <;> decide +kernel) logits

#axiomsClean at_source
#axiomsClean safe
#axiomsClean readback
#axiomsClean row_value
#axiomsClean executeWithBounds
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateLogNormalizer
