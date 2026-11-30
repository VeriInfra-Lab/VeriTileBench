import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientDerivative
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientDerivativeWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open CandidateGradientNormalize (scoreAddress score_address)
open CandidateGradientDerivative

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 1900000

abbrev Zeros (s : State Word) (r : RegionName) (count : Nat) :=
  MemoryAs s r count (fun _ => fp zero32)

private theorem sub_cell (s : State Word) (seq : Sequence) (i : Nat) (fit : i < 131072)
    (left : Zeros s (input seq .subtract) 131072) (right : Zeros s (rightInput seq .subtract) 1024) :
    FP.sub .ieeeValue ((s.mem (input seq .subtract) (scoreAddress i)).read .real).f32
      ((s.mem (rightInput seq .subtract) (rightAddress .subtract i)).read .real).f32 = zero32 := by
  rw [score_address i fit, left i fit, right _ (right_fit .subtract i)]
  simp only [read_fp]
  decide +kernel

private theorem mul_cell (s : State Word) (seq : Sequence) (i : Nat) (fit : i < 131072)
    (active : Nat → Bool)
    (left : MemoryAs s (input seq .multiply) 131072 (fun i => fp (if active i then one32 else zero32)))
    (right : Zeros s (rightInput seq .multiply) 131072) :
    FP.mul .ieeeValue ((s.mem (input seq .multiply) (scoreAddress i)).read .real).f32
      ((s.mem (rightInput seq .multiply) (scoreAddress i)).read .real).f32 = zero32 := by
  rw [score_address i fit, left i fit, right i fit]
  simp only [read_fp]
  exact ZeroDot.weight_mul_zero _

private theorem sub_word (rest : Algebra Word) (s : State Word) (seq : Sequence) (rows : Nat)
    (fit : rows ≤ 131072)
    (left : Zeros s (input seq .subtract) 131072) (right : Zeros s (rightInput seq .subtract) 1024) :
    Zeros (evaluate rest rows seq .subtract s).val (output seq .subtract) rows := by
  intro i live
  have cell := congrArg fp (sub_cell s seq i (live.trans_le fit) left right)
  cases seq <;> simp only [evaluate, output]
  all_goals rw [dense_at rows _ _ _ i live]
  all_goals exact cell

private theorem mul_word (rest : Algebra Word) (s : State Word) (seq : Sequence) (rows : Nat)
    (fit : rows ≤ 131072) (active : Nat → Bool)
    (left : MemoryAs s (input seq .multiply) 131072 (fun i => fp (if active i then one32 else zero32)))
    (right : Zeros s (rightInput seq .multiply) 131072) :
    Zeros (evaluate rest rows seq .multiply s).val (output seq .multiply) rows := by
  intro i live
  have cell := congrArg fp (mul_cell s seq i (live.trans_le fit) active left right)
  cases seq <;> simp only [evaluate, output]
  all_goals rw [dense_at rows _ _ _ i live]
  all_goals exact cell

private abbrev slice (seq : Sequence) (stage : Stage) :=
  (Kernels.candidate.surfaceBody.drop (offset seq stage)).take 5

attribute [local irreducible] Kernels.candidate evaluate in
theorem subtract (rest : Algebra Word) (s : State Word) (seq : Sequence)
    (left : Zeros s (input seq .subtract) 131072) (right : Zeros s (rightInput seq .subtract) 1024) :
    ∃ t, Trace (backend rest) WitnessInput.bounds (slice seq .subtract) s t ∧
      Zeros t (output seq .subtract) 131072 :=
  ⟨_, execute rest seq .subtract s, sub_word rest s seq 131072 (Nat.le_refl _) left right⟩

attribute [local irreducible] Kernels.candidate evaluate in
theorem multiply (rest : Algebra Word) (s : State Word) (seq : Sequence) (active : Nat → Bool)
    (left : MemoryAs s (input seq .multiply) 131072 (fun i => fp (if active i then one32 else zero32)))
    (right : Zeros s (rightInput seq .multiply) 131072) :
    ∃ t, Trace (backend rest) WitnessInput.bounds (slice seq .multiply) s t ∧
      Zeros t (output seq .multiply) 131072 :=
  ⟨_, execute rest seq .multiply s, mul_word rest s seq 131072 (Nat.le_refl _) active left right⟩

#axiomsClean subtract
#axiomsClean multiply
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientDerivativeWords
