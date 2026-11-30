import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateValueCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf read_fp model witnessRest elementary widthCandidate62 widthCandidate73
   runCandidate62 runCandidate73 safeCandidate62 safeCandidate73)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink
open CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateNormalization (probabilityWord probRegion)
open CandidateNormalizationSource (names target slice)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3900000
attribute [local irreducible] List.finRange TileShape.allIndices

def output : Sequence → RegionName
  | .first => "candidate_vto_copy_32"
  | .second => "candidate_vto_copy_35"

def offset : Sequence → Nat
  | .first => 329
  | .second => 396

private def oldProb : Sequence → RegionName
  | .first => "candidate_vsoftmax"
  | .second => "candidate_vsoftmax_1"

private def oldOutput : Sequence → RegionName
  | .first => "candidate_vto_copy_22"
  | .second => "candidate_vto_copy_25"

private abbrev limits := WitnessBounds.bounds
private abbrev former := sourceBounds names limits
private abbrev primitive (rest : Algebra Word) := withKeyWidth (CandidateScores.argument rest)

private def code (rows : Nat) : Sequence → ComputeKernel
  | .first => widthCandidate62 rows
  | .second => widthCandidate73 rows

private theorem source (seq : Sequence) :
    ProgramCorrespondence names (code 131072 seq).surfaceBody (slice target (offset seq) 5) := by
  cases seq
  · exact CandidateNormalizationSource.first_cast
  · exact CandidateNormalizationSource.second_cast

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence) :
    {t : State Word // run (model (witnessRest rest)) (code rows seq).surfaceBody s = some t} :=
  match seq with
  | .first => runCandidate62 (witnessRest rest) rows s
  | .second => runCandidate73 (witnessRest rest) rows s

private theorem cast_word (rest : Algebra Word) (s : State Word) (r : RegionName)
    (input : MemoryAs s r 131072 probabilityWord) (i : Nat) (live : i < 131072) :
    Cell.mk .bf16 ((model (witnessRest rest)).cast none .real .bf16 ((s.mem r i).read .real)) =
      bf (CandidateValueWeights.word i) := by
  rw [input i live, probabilityWord, read_fp]
  exact congrArg (Cell.mk .bf16) (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary (witnessRest rest)) none _)

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (input : MemoryAs s (oldProb seq) 131072 probabilityWord) :
    MemoryAs (evaluate rest rows s seq).val (oldOutput seq) rows (fun i => bf (CandidateValueWeights.word i)) := by
  intro i live
  have within := live.trans_le rowsFit
  have address : i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128 = i := by omega
  cases seq <;> simp only [evaluate, oldProb, oldOutput, runCandidate62, runCandidate73] at input ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    change Cell.mk .bf16 ((model (witnessRest rest)).cast none .real .bf16
      ((s.mem _ (i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128)).read .real)) = _
    rw [address]
    exact cast_word rest s _ input i within

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (outFit : rows ≤ former (oldOutput seq)) :
    Safety.traceSafeList (model (witnessRest rest)) former (code rows seq).surfaceBody s := by
  cases seq
  · exact safeCandidate62 (witnessRest rest) rows s former (by decide +kernel) rowsFit outFit
  · exact safeCandidate73 (witnessRest rest) rows s former (by decide +kernel) rowsFit outFit

attribute [local irreducible] evaluate in
private theorem run_words (rest : Algebra Word) (rows : Nat) (s : State Word) (seq : Sequence)
    (rowsFit : rows ≤ 131072) (outFit : rows ≤ former (oldOutput seq))
    (input : MemoryAs s (oldProb seq) 131072 probabilityWord) :
    ∃ t, Trace (backend rest) former (code rows seq).surfaceBody s t ∧
      MemoryAs t (oldOutput seq) rows (fun i => bf (CandidateValueWeights.word i)) := by
  let p := primitive rest
  let t := evaluate p rows s seq
  have ran : Trace (backend rest) former (code rows seq).surfaceBody s t.val :=
    ⟨t.property, safe p rows s seq rowsFit outFit⟩
  exact ⟨t.val, ran, words p rows s seq rowsFit input⟩

attribute [local irreducible] relabel local_mla_fa4_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (seq : Sequence)
    (input : MemoryAs s (probRegion seq) 131072 probabilityWord) :
    ∃ t, Trace (backend rest) limits (slice target (offset seq) 5) s t ∧
      MemoryAs t (output seq) 131072 (fun i => bf (CandidateValueWeights.word i)) := by
  have inputRenamed := source_memory (names := names) (source := oldProb seq)
    (show names.regions (oldProb seq) = probRegion seq by cases seq <;> decide +kernel) input
  obtain ⟨t, ran, weights⟩ := run_words rest 131072 (relabel names.symm s) seq (Nat.le_refl _)
    (by cases seq <;> decide +kernel) inputRenamed
  exact ⟨relabel names t, (source seq).transfer_trace (backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (source := oldOutput seq) (target := output seq)
      (by cases seq <;> decide +kernel) weights⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateValueCast
