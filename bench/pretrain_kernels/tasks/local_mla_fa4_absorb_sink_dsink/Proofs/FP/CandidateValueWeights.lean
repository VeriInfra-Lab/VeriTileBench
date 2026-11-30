import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SelectedWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate73OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_fp elementary model canonical_fp32_load)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14500000
attribute [local irreducible] List.finRange TileShape.allIndices

private def sourceOffset (i : Nat) := i / 16384 % 8 * 16512 + i / 128 % 128 * 129 + i % 128

private def causal (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩

private def lane (i : Nat) : Fin 129 :=
  ⟨i % 128, (Nat.mod_lt i (by decide : 0 < 128)).trans (by decide)⟩

def word (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (CandidateRowWords.probability (causal i) (lane i))

private theorem source_row (i : Nat) : CandidateNormalization.causalRow (sourceOffset i) = causal i := by
  apply Fin.ext
  simp only [CandidateNormalization.causalRow, causal, sourceOffset]
  omega

private theorem source_lane (i : Nat) : CandidateNormalization.causalLane (sourceOffset i) = lane i := by
  apply Fin.ext
  simp only [CandidateNormalization.causalLane, lane, sourceOffset]
  omega

private theorem source_fit (i : Nat) : sourceOffset i < 132096 := by
  unfold sourceOffset
  omega

theorem product (i : Nat) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (word i)) (FP.cast .fp32 .ieeeValue plus16) = zero32 :=
  CandidateRowWords.zero_value_product (causal i) (lane i)

private theorem narrow (rest : Algebra Word) (s : State Word) (source : RegionName)
    (before : MemoryAs s source 132096 CandidateNormalization.probabilityCell) (i : Nat) :
    Cell.mk .bf16 ((model rest).cast none .real .bf16 ((s.mem source (sourceOffset i)).read .real)) =
      bf (word i) := by
  rw [before _ (source_fit i), CandidateNormalization.probabilityCell, read_fp, source_row, source_lane]
  exact congrArg (Cell.mk .bf16) (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary rest) none _)

theorem first (rest : Algebra Word) (rows : Nat) (s : State Word)
    (before : MemoryAs s "candidate_vsoftmax" 132096 CandidateNormalization.probabilityCell) :
    MemoryAs (runCandidate62 rest rows s).val "candidate_vto_copy_25" rows (fun i => bf (word i)) := by
  intro i live
  simp only [runCandidate62]
  rw [dense_at rows "candidate_vto_copy_25" _ _ i live]
  exact narrow rest s "candidate_vsoftmax" before i

theorem second (rest : Algebra Word) (rows : Nat) (s : State Word)
    (before : MemoryAs s "candidate_vsoftmax_1" 132096 CandidateNormalization.probabilityCell) :
    MemoryAs (runCandidate73 rest rows s).val "candidate_vto_copy_29" rows (fun i => bf (word i)) := by
  intro i live
  simp only [runCandidate73]
  rw [dense_at rows "candidate_vto_copy_29" _ _ i live]
  exact narrow rest s "candidate_vsoftmax_1" before i

#axiomsClean product
#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights
