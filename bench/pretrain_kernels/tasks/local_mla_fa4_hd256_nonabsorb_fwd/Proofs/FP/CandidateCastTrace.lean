import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate10Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate12Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate13Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runCandidate10 runCandidate11 runCandidate12 runCandidate13 runCandidate14 runCandidate15

theorem trace_candidate_cast_10 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 256 ≤ b "candidate_vadd") (write : 256 ≤ b "candidate_vto_copy_1") :
    Trace (NonAbsorbWideScore.model primitive) b candidate10.surfaceBody s (runCandidate10 primitive 256 s).val := by
  have source : candidate10.surfaceBody = (widthCandidate10 256).surfaceBody :=
    candidate10_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate10_exact.symm)
  rw [source]
  exact ⟨(runCandidate10 primitive 256 s).property,
    safeCandidate10 primitive 256 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_10

theorem trace_candidate_cast_11 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 524288 ≤ b "candidate_vmul_2") (write : 524288 ≤ b "candidate_vto_copy_2") :
    Trace (projectionModel primitive) b candidate11.surfaceBody s (runCandidate11 primitive 524288 s).val := by
  have source : candidate11.surfaceBody = (widthCandidate11 524288).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate11_exact.symm
  rw [source]
  exact ⟨(runCandidate11 primitive 524288 s).property,
    safeCandidate11 primitive 524288 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_11

theorem trace_candidate_cast_12 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 163840 ≤ b "candidate_vmul_3") (write : 163840 ≤ b "candidate_vto_copy_3") :
    Trace (NonAbsorbWideScore.model primitive) b candidate12.surfaceBody s (runCandidate12 primitive 163840 s).val := by
  have source : candidate12.surfaceBody = (widthCandidate12 163840).surfaceBody :=
    candidate12_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate12_exact.symm)
  rw [source]
  exact ⟨(runCandidate12 primitive 163840 s).property,
    safeCandidate12 primitive 163840 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_12

theorem trace_candidate_cast_13 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 256 ≤ b "candidate_vadd_1") (write : 256 ≤ b "candidate_vto_copy_4") :
    Trace (NonAbsorbWideScore.model primitive) b candidate13.surfaceBody s (runCandidate13 primitive 256 s).val := by
  have source : candidate13.surfaceBody = (widthCandidate13 256).surfaceBody :=
    candidate13_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate13_exact.symm)
  rw [source]
  exact ⟨(runCandidate13 primitive 256 s).property,
    safeCandidate13 primitive 256 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_13

theorem trace_candidate_cast_14 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 917504 ≤ b "candidate_vmul_5") (write : 917504 ≤ b "candidate_vto_copy_5") :
    Trace (projectionModel primitive) b candidate14.surfaceBody s (runCandidate14 primitive 917504 s).val := by
  have source : candidate14.surfaceBody = (widthCandidate14 917504).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate14_exact.symm
  rw [source]
  exact ⟨(runCandidate14 primitive 917504 s).property,
    safeCandidate14 primitive 917504 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_14

theorem trace_candidate_cast_15 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 1048576 ≤ b "candidate_vmul_6") (write : 1048576 ≤ b "candidate_vto_copy_6") :
    Trace (projectionModel primitive) b candidate15.surfaceBody s (runCandidate15 primitive 1048576 s).val := by
  have source : candidate15.surfaceBody = (widthCandidate15 1048576).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate15_exact.symm
  rw [source]
  exact ⟨(runCandidate15 primitive 1048576 s).property,
    safeCandidate15 primitive 1048576 s b read (Nat.le_refl _) write⟩

#axiomsClean trace_candidate_cast_15

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
