import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueProducts

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceFirstStableAttention.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSecondStableAttention.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseStableSoftmax

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (softmaxValue)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds arithmetic
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds

private def donorOffset : Sequence → Nat
  | .first => 310
  | .second => 366

private def oldScore : Sequence → RegionName
  | .first => "candidate_vmasked_fill_2"
  | .second => "candidate_vmasked_fill_3"

private def oldProb : Sequence → RegionName
  | .first => "candidate_vsoftmax"
  | .second => "candidate_vsoftmax_1"

private def softmaxCode (rows : Nat) : Sequence → ComputeKernel
  | .first => widthCandidate61 rows
  | .second => widthCandidate72 rows

private def row (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩
private def lane (i : Nat) : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩

def probabilityWord (i : Nat) : Cell Word := fp (local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.probability (row i) (lane i))

private def address (i j : Nat) : Nat := i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + j % 128

private theorem fit (i j : Nat) : address i j < 131072 := by unfold address; omega

private theorem addressed_logit (i : Nat) (j : Fin 128) :
    newCausalWord (address i j.val) = local_mla_fa4_absorb_dx.CandidateRowWords.logit (row i) j := by
  have h := j.isLt
  have row_at : (address i j.val) / 128 % 128 = (row i).val := by unfold address row; dsimp; omega
  have lane_at : address i j.val % 128 = j.val := by unfold address; omega
  unfold newCausalWord causalOff local_mla_fa4_absorb_dx.CandidateRowWords.logit
  rw [row_at, lane_at]
  by_cases active : j.val ≤ (row i).val
  · have h : ¬ ((row i).val : Int) < (j.val : Int) := by omega
    simp [h, active]
  · have h : ((row i).val : Int) < (j.val : Int) := by omega
    simp [h, active]

private theorem normalized_at (rest : Algebra Word) (rows : Nat) (s : State Word) (r : RegionName)
    (input : MemoryAs s r 131072 (fun i => fp (newCausalWord i))) (i : Fin rows) :
    let logits : Values Word .real [rows,128] :=
      fun p => (s.mem r (address p.1.val p.2.1.val)).read .real
    Cell.mk .real (softmaxValue (elementary (witnessRest rest)) logits i
      ((s.mem r (address i.val (lane i.val).val)).read .real)) = probabilityWord i.val := by
  dsimp only
  let logits : Values Word .real [rows,128] :=
    fun p => (s.mem r (address p.1.val p.2.1.val)).read .real
  have reads (j : Fin 128) :
      logits (i, j, PUnit.unit) = store32 (local_mla_fa4_absorb_dx.CandidateRowWords.logit (row i.val) j) := by
    change (s.mem r (address i.val j.val)).read .real = _
    rw [input _ (fit _ _), read_fp, addressed_logit]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) logits i
      (logits (i, lane i.val, PUnit.unit))) = _
  rw [reads, local_mla_fa4_absorb_dx.CandidateRowWords.normalized rest logits i (row i.val) (lane i.val) reads]
  rfl

private def evaluateSoftmax (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence) :
    {t : State Word // run (model (witnessRest rest)) (softmaxCode rows seq).surfaceBody s = some t} :=
  match seq with
  | .first => runCandidate61 (witnessRest rest) rows s
  | .second => runCandidate72 (witnessRest rest) rows s

private theorem softmaxWords (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (input : MemoryAs s (oldScore seq) 131072 (fun i => fp (newCausalWord i))) :
    MemoryAs (evaluateSoftmax rest rows s seq).val (oldProb seq) rows probabilityWord := by
  intro i live
  cases seq <;> simp only [evaluateSoftmax, oldScore, oldProb, runCandidate61, runCandidate72] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    have observed := normalized_at rest rows s _ input ⟨i, live⟩
    simpa only [address, lane, Fin.val_mk, Nat.mod_mod] using observed

private theorem softmaxSafe (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (readFit : 131072 ≤ former (oldScore seq)) (outFit : rows ≤ former (oldProb seq)) :
    Safety.traceSafeList (model (witnessRest rest)) former (softmaxCode rows seq).surfaceBody s := by
  cases seq
  · exact safeCandidate61 (witnessRest rest) rows s former readFit rowsFit outFit
  · exact safeCandidate72 (witnessRest rest) rows s former readFit rowsFit outFit

private def oldOutput : Sequence → RegionName
  | .first => "candidate_vto_copy_22"
  | .second => "candidate_vto_copy_25"

private def castCode (rows : Nat) : Sequence → ComputeKernel
  | .first => widthCandidate62 rows
  | .second => widthCandidate73 rows

private def evaluateCast (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence) :
    {t : State Word // run (model (witnessRest rest)) (castCode rows seq).surfaceBody s = some t} :=
  match seq with
  | .first => runCandidate62 (witnessRest rest) rows s
  | .second => runCandidate73 (witnessRest rest) rows s

private theorem cast_word (rest : Algebra Word) (s : State Word) (r : RegionName)
    (input : MemoryAs s r 131072 probabilityWord) (i : Nat) (live : i < 131072) :
    Cell.mk .bf16 ((model (witnessRest rest)).cast none .real .bf16 ((s.mem r i).read .real)) =
      bf (CandidateValueWeights.word i) := by
  rw [input i live, probabilityWord, read_fp]
  exact congrArg (Cell.mk .bf16) (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary (witnessRest rest)) none _)

private theorem castWords (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (input : MemoryAs s (oldProb seq) 131072 probabilityWord) :
    MemoryAs (evaluateCast rest rows s seq).val (oldOutput seq) rows (fun i => bf (CandidateValueWeights.word i)) := by
  intro i live
  have within := live.trans_le rowsFit
  have address : i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128 = i := by omega
  cases seq <;> simp only [evaluateCast, oldProb, oldOutput, runCandidate62, runCandidate73] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    change Cell.mk .bf16 ((model (witnessRest rest)).cast none .real .bf16
      ((s.mem _ (i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128)).read .real)) = _
    rw [address]
    exact cast_word rest s _ input i within

private theorem castSafe (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (outFit : rows ≤ former (oldOutput seq)) :
    Safety.traceSafeList (model (witnessRest rest)) former (castCode rows seq).surfaceBody s := by
  cases seq
  · exact safeCandidate62 (witnessRest rest) rows s former (by decide +kernel) rowsFit outFit
  · exact safeCandidate73 (witnessRest rest) rows s former (by decide +kernel) rowsFit outFit

private theorem layout (seq : Sequence) :
    (softmaxCode 131072 seq).surfaceBody ++ (castCode 131072 seq).surfaceBody =
      ((ReferenceFirstStableAttention.donorBody.drop (donorOffset seq)).take 16) := by
  cases seq <;> rfl

attribute [local irreducible] evaluateSoftmax evaluateCast in
private theorem execute_words (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : MemoryAs s (oldScore seq) 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (model (witnessRest rest)) former
      ((ReferenceFirstStableAttention.donorBody.drop (donorOffset seq)).take 16) s t ∧
      MemoryAs t (oldProb seq) 131072 probabilityWord ∧
      MemoryAs t (oldOutput seq) 131072 (fun i => bf (CandidateValueWeights.word i)) := by
  let a := evaluateSoftmax rest 131072 s seq
  let t := evaluateCast rest 131072 a.val seq
  have probability := softmaxWords rest 131072 s seq input
  have first : Trace (model (witnessRest rest)) former (softmaxCode 131072 seq).surfaceBody s a.val :=
    ⟨a.property, softmaxSafe rest 131072 s seq (by decide) (by cases seq <;> decide +kernel)
      (by cases seq <;> decide +kernel)⟩
  have second : Trace (model (witnessRest rest)) former (castCode 131072 seq).surfaceBody a.val t.val :=
    ⟨t.property, castSafe rest 131072 a.val seq (by decide) (by cases seq <;> decide +kernel)⟩
  have retains : (castCode 131072 seq).surfaceBody.all (avoids (oldProb seq)) = Bool.true := by
    cases seq <;> decide +kernel
  have observed : MemoryAs t.val (oldProb seq) 131072 probabilityWord := fun i inside =>
    (preserved (model (witnessRest rest)) _ i _ retains a.val t.val second.ran).trans (probability i inside)
  exact ⟨t.val, pin (first.concat second) (layout seq), observed,
    castWords rest 131072 a.val seq (by decide) probability⟩

private def targetOffset : Sequence → Nat
  | .first => 310
  | .second => 362

def scores : Sequence → RegionName
  | .first => "vmasked_fill_2"
  | .second => "vmasked_fill_3"

def probabilityRegion : Sequence → RegionName
  | .first => "vsoftmax"
  | .second => "vsoftmax_1"

def weightRegion : Sequence → RegionName
  | .first => "vto_copy_23"
  | .second => "vto_copy_26"

private def names : Sequence → Renaming
  | .first => ReferenceFirstStableAttention.names
  | .second => ReferenceSecondStableAttention.names

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : MemoryAs s (scores seq) 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (model (witnessRest rest)) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop (targetOffset seq)).take 16) s t ∧
      MemoryAs t (probabilityRegion seq) 131072 probabilityWord ∧
      MemoryAs t (weightRegion seq) 131072 (fun i => bf (CandidateValueWeights.word i)) := by
  let map := names seq
  have scoreName : map.regions (oldScore seq) = scores seq := by cases seq <;> decide +kernel
  obtain ⟨t, ran, words, narrowed⟩ := execute_words rest seq (relabel map.symm s)
    (source_memory (names := map) scoreName input)
  have actual : Trace (model (witnessRest rest)) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop (targetOffset seq)).take 16) s (relabel map t) := by
    cases seq
    · exact ReferenceFirstStableAttention.Block.transport _ s t ran
    · exact ReferenceSecondStableAttention.Block.transport _ s t ran
  have probName : map.regions (oldProb seq) = probabilityRegion seq := by cases seq <;> decide +kernel
  have weightName : map.regions (oldOutput seq) = weightRegion seq := by cases seq <;> decide +kernel
  exact ⟨relabel map t, actual, target_memory (names := map) probName words,
    target_memory (names := map) weightName narrowed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseStableSoftmax
