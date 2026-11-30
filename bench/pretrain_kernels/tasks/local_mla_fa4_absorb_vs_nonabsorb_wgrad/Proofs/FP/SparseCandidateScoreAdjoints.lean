import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateRecomputedScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateRows
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseScoreAdjoint.Dot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseScoreAdjoint.Subtract
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseScoreAdjoint.Multiply
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScoreAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientDerivativeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateScoreAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_dx.CandidateProjections (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 18000000
attribute [local irreducible] relabel

private abbrev ZeroWords (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

private theorem zero_products (s : State Word)
    (upstream : MemoryAs s "candidate_vto_copy_39" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i)))
    (values : ZeroWords s "candidate_vto_copy_38" 131072) :
    CandidateScoreAdjointTileWords.Products s := by
  intro i j hi hj
  rw [upstream i hi, values j hj]
  simp only [read_fp]
  unfold SparseCandidateCasts.wideUpstream SparseGradientProjection.projectedGradient
  split <;> decide +kernel

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

private abbrev target := CandidateSparseScoreAdjoint.targetBody

private theorem compose (body : List ComputeStmt) (start first second : Nat) :
    (body.drop start).take first ++ (body.drop (start + first)).take second =
      (body.drop start).take (first + second) := by
  rw [← List.drop_drop, ← List.take_add]

theorem execute (rest : Algebra Word) (s : State Word)
    (upstream : MemoryAs s "candidate_vto_copy_40" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i)))
    (values : ZeroWords s "candidate_vto_copy_39" 131072)
    (probability : MemoryAs s "candidate_vexp" 131072
      (fun i => fp (CandidateGradientNormalizeWords.probability i)))
    (rows : ZeroWords s "candidate_vsum_1" 1024) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((target.drop 498).take 14) s t ∧
      ZeroWords t "candidate_vmul_25" 131072 := by
  let names := CandidateSparseScoreAdjoint.names
  let seed := relabel names.symm s
  let M := backend rest
  obtain ⟨a, matrix, matrixWords⟩ := CandidateScoreAdjointTileWords.execute rest CandidateSparseScoreAdjoint.former seed
    (zero_products seed (source_memory (names := names) (by decide +kernel) upstream)
      (source_memory (names := names) (by decide +kernel) values))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dot := pin matrix CandidateScoreAdjointTile.source
  have rowsSeed : ZeroWords seed "candidate_vsum_1" 1024 :=
    source_memory (names := names) (by decide +kernel) rows
  obtain ⟨b, sub, diff⟩ := CandidateGradientDerivativeWords.subtract rest a .first matrixWords
    (keep dot (by decide +kernel) rowsSeed)
  have probabilitySeed : MemoryAs seed "candidate_vexp" 131072
      (fun i => fp (CandidateGradientNormalizeWords.probability i)) :=
    source_memory (names := names) (by decide +kernel) probability
  have probabilityB := keep (dot.concat sub) (by decide +kernel) probabilitySeed
  have left : MemoryAs b (CandidateGradientDerivative.input .first .multiply) 131072
      (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
    have same (i : Nat) : (if !(causalOff i) then one32 else zero32) =
        CandidateGradientNormalizeWords.probability i := by
      cases h : causalOff i <;> simp [CandidateGradientNormalizeWords.probability, h]
    simpa only [same] using probabilityB
  obtain ⟨t, mul, delta⟩ := CandidateGradientDerivativeWords.multiply rest b .first
    (fun i => !(causalOff i)) left diff
  have actualDot := CandidateSparseScoreAdjoint.Dot.transport M s a dot
  have aState : relabel names.symm (relabel names a) = a := relabel_inverse names.symm a
  have bState : relabel names.symm (relabel names b) = b := relabel_inverse names.symm b
  have actualSub := CandidateSparseScoreAdjoint.Subtract.transport M (relabel names a) b (by rw [aState]; exact sub)
  have actualMul := CandidateSparseScoreAdjoint.Multiply.transport M (relabel names b) t (by rw [bState]; exact mul)
  have walk := pin (actualDot.concat actualSub) (compose target 498 4 5)
  exact ⟨relabel names t, pin (walk.concat actualMul) (compose target 498 9 5),
    target_memory (names := names) (by decide +kernel) delta⟩

theorem early (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((target.drop 426).take 86) s t ∧
      ZeroWords t "candidate_vmul_25" 131072 ∧
      MemoryAs t "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i)) ∧
      MemoryAs t "candidate_vto_copy_40" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i)) ∧
      SparseCandidateCasts.WideHeads t "candidate_vto_copy_37" Bool.true := by
  obtain ⟨a, before, prob, upstream, values, joined, query⟩ := SparseCandidateRecomputedScores.early rest s input
  obtain ⟨b, rowRun, rows⟩ := SparseCandidateRows.execute rest a upstream joined
  obtain ⟨t, grad, delta⟩ := execute rest b
    (retain rowRun (by decide +kernel) upstream)
    (retain rowRun (by decide +kernel) values)
    (retain rowRun (by decide +kernel) prob) rows
  have suffix := pin (rowRun.concat grad) (compose target 487 11 14)
  exact ⟨t, pin (before.concat suffix) (compose target 426 61 25), delta,
    retain suffix (by decide +kernel) prob, retain suffix (by decide +kernel) upstream,
    retain suffix (by decide +kernel) query⟩

#axiomsClean execute
#axiomsClean early

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateScoreAdjoints
