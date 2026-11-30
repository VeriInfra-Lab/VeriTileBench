import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (softmaxValue)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord scaledHDScore projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp model elementary witnessRest read_fp causalOff canonical_fp32_load widthCandidate61 widthCandidate72
    runCandidate61 runCandidate72 safeCandidate61 safeCandidate72)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateNormalizationSource (names donor target slice)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3300000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev former := sourceBounds names limits
private abbrev primitive (rest : Algebra Word) :=
  withBf16Sums (projectionRest (literalRest (withKeyWidth (withLog rest))))

private theorem model_eq (rest : Algebra Word) : model (witnessRest (primitive rest)) = backend rest := rfl

def scoreRegion : Sequence → RegionName
  | .first => "candidate_vmasked_fill_4"
  | .second => "candidate_vmasked_fill_5"

def probRegion : Sequence → RegionName
  | .first => "candidate_vsoftmax_2"
  | .second => "candidate_vsoftmax_3"

def offset : Sequence → Nat
  | .first => 318
  | .second => 385

private def oldScore : Sequence → RegionName
  | .first => "candidate_vmasked_fill_2"
  | .second => "candidate_vmasked_fill_3"

private def oldProb : Sequence → RegionName
  | .first => "candidate_vsoftmax"
  | .second => "candidate_vsoftmax_1"

private def code (rows : Nat) : Sequence → ComputeKernel
  | .first => widthCandidate61 rows
  | .second => widthCandidate72 rows

private theorem source (seq : Sequence) :
    ProgramCorrespondence names (code 131072 seq).surfaceBody (slice target (offset seq) 11) := by
  cases seq
  · exact CandidateNormalizationSource.first_probability
  · exact CandidateNormalizationSource.second_probability

private def row (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩
private def lane (i : Nat) : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩

def probabilityWord (i : Nat) : Cell Word := fp (probability (row i) (lane i))

private def address (i j : Nat) : Nat := i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + j % 128

private theorem fit (i j : Nat) : address i j < 131072 := by unfold address; omega

private theorem addressed_logit (i : Nat) (j : Fin 128) :
    newCausalHDWord (address i j.val) = CandidateRowWords.logit (row i) j := by
  have h := j.isLt
  have row_at : (address i j.val) / 128 % 128 = (row i).val := by unfold address row; dsimp; omega
  have lane_at : address i j.val % 128 = j.val := by unfold address; omega
  unfold newCausalHDWord causalOff CandidateRowWords.logit
  rw [row_at, lane_at]
  by_cases active : j.val ≤ (row i).val
  · have h : ¬ ((row i).val : Int) < (j.val : Int) := by omega
    simp [h, active]
  · have h : ((row i).val : Int) < (j.val : Int) := by omega
    simp [h, active]

private theorem normalized_at (rest : Algebra Word) (rows : Nat) (s : State Word) (r : RegionName)
    (input : MemoryAs s r 131072 (fun i => fp (newCausalHDWord i))) (i : Fin rows) :
    let logits : Values Word .real [rows,128] :=
      fun p => (s.mem r (address p.1.val p.2.1.val)).read .real
    Cell.mk .real (softmaxValue (elementary (witnessRest rest)) logits i
      ((s.mem r (address i.val (lane i.val).val)).read .real)) = probabilityWord i.val := by
  dsimp only
  let logits : Values Word .real [rows,128] :=
    fun p => (s.mem r (address p.1.val p.2.1.val)).read .real
  have reads (j : Fin 128) :
      logits (i, j, PUnit.unit) = store32 (CandidateRowWords.logit (row i.val) j) := by
    change (s.mem r (address i.val j.val)).read .real = _
    rw [input _ (fit _ _), read_fp, addressed_logit]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) logits i
      (logits (i, lane i.val, PUnit.unit))) = _
  rw [reads, CandidateRowWords.normalized rest logits i (row i.val) (lane i.val) reads]
  rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence) :
    {t : State Word // run (model (witnessRest rest)) (code rows seq).surfaceBody s = some t} :=
  match seq with
  | .first => runCandidate61 (witnessRest rest) rows s
  | .second => runCandidate72 (witnessRest rest) rows s

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (input : MemoryAs s (oldScore seq) 131072 (fun i => fp (newCausalHDWord i))) :
    MemoryAs (evaluate rest rows s seq).val (oldProb seq) rows probabilityWord := by
  intro i live
  cases seq <;> simp only [evaluate, oldScore, oldProb, runCandidate61, runCandidate72] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    have observed := normalized_at rest rows s _ input ⟨i, live⟩
    simpa only [address, lane, Fin.val_mk, Nat.mod_mod] using observed

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (readFit : 131072 ≤ former (oldScore seq)) (outFit : rows ≤ former (oldProb seq)) :
    Safety.traceSafeList (model (witnessRest rest)) former (code rows seq).surfaceBody s := by
  cases seq
  · exact safeCandidate61 (witnessRest rest) rows s former readFit rowsFit outFit
  · exact safeCandidate72 (witnessRest rest) rows s former readFit rowsFit outFit

attribute [local irreducible] evaluate in
private theorem run_words (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (outFit : rows ≤ former (oldProb seq))
    (input : MemoryAs s (oldScore seq) 131072 (fun i => fp (newCausalHDWord i))) :
    ∃ t, Trace (backend rest) former (code rows seq).surfaceBody s t ∧
      MemoryAs t (oldProb seq) rows probabilityWord := by
  let p := primitive rest
  let t := evaluate p rows s seq
  have raw : Trace (model (witnessRest p)) former (code rows seq).surfaceBody s t.val :=
    ⟨t.property, safe p rows s seq rowsFit (by cases seq <;> decide +kernel) outFit⟩
  exact ⟨t.val, model_eq rest ▸ raw, words p rows s seq input⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (seq : Sequence)
    (scores : MemoryAs s (scoreRegion seq) 131072 (fun i => fp (newCausalHDWord i))) :
    ∃ t, Trace (backend rest) limits (slice target (offset seq) 11) s t ∧
      MemoryAs t (probRegion seq) 131072 probabilityWord := by
  have scoresRenamed := source_memory (names := names) (source := oldScore seq)
    (show names.regions (oldScore seq) = scoreRegion seq by cases seq <;> decide +kernel) scores
  obtain ⟨t, ran, probability⟩ := run_words rest 131072 (relabel names.symm s) seq (Nat.le_refl _)
    (by cases seq <;> decide +kernel) scoresRenamed
  exact ⟨relabel names t, (source seq).transfer_trace (backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := probRegion seq)
      (by cases seq <;> decide +kernel) probability⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateNormalization
