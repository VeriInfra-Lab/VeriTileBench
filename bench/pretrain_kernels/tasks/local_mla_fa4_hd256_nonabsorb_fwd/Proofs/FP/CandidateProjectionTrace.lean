import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate0Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate1Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate2Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate4Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate5Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate6Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate9Words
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

def candidateProjectionPorts : List (RegionName × Nat) := [
  ("candidate_vadd", 256),
  ("candidate_vadd_1", 256),
  ("candidate_vmul", 131072),
  ("candidate_vmul_1", 256),
  ("candidate_vmul_2", 524288),
  ("candidate_vmul_3", 163840),
  ("candidate_vmul_4", 256),
  ("candidate_vmul_5", 917504),
  ("candidate_vmul_6", 1048576),
  ("candidate_vto_copy", 131072),
  ("parameter0", 131072),
  ("parameter1", 256),
  ("parameter2", 524288),
  ("parameter3", 163840),
  ("parameter4", 256),
  ("parameter5", 917504),
  ("parameter6", 1048576)]

attribute [local irreducible] runCandidate0 runCandidate1 runCandidate2 runCandidate3 runCandidate4 runCandidate5 runCandidate6 runCandidate7 runCandidate8 runCandidate9

theorem trace_candidate_projection_0 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 131072 ≤ b "parameter0") (output : 131072 ≤ b "candidate_vmul") :
    Trace (NonAbsorbWideScore.model primitive) b candidate0.surfaceBody s
      (runCandidate0 primitive 131072 s).val := by
  have source : candidate0.surfaceBody = (widthCandidate0 131072).surfaceBody :=
    candidate0_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate0_exact.symm)
  rw [source]
  exact ⟨(runCandidate0 primitive 131072 s).property,
    safeCandidate0 primitive 131072 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_0

theorem trace_candidate_projection_1 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "parameter1") (output : 256 ≤ b "candidate_vmul_1") :
    Trace (NonAbsorbWideScore.model primitive) b candidate1.surfaceBody s
      (runCandidate1 primitive 256 s).val := by
  have source : candidate1.surfaceBody = (widthCandidate1 256).surfaceBody :=
    candidate1_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate1_exact.symm)
  rw [source]
  exact ⟨(runCandidate1 primitive 256 s).property,
    safeCandidate1 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_1

theorem trace_candidate_projection_2 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "candidate_vmul_1") (output : 256 ≤ b "candidate_vadd") :
    Trace (NonAbsorbWideScore.model primitive) b candidate2.surfaceBody s
      (runCandidate2 primitive 256 s).val := by
  have source : candidate2.surfaceBody = (widthCandidate2 256).surfaceBody :=
    candidate2_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate2_exact.symm)
  rw [source]
  exact ⟨(runCandidate2 primitive 256 s).property,
    safeCandidate2 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_2

theorem trace_candidate_projection_3 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 524288 ≤ b "parameter2") (output : 524288 ≤ b "candidate_vmul_2") :
    Trace (projectionModel primitive) b candidate3.surfaceBody s
      (runCandidate3 primitive 524288 s).val := by
  have source : candidate3.surfaceBody = (widthCandidate3 524288).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate3_exact.symm
  rw [source]
  exact ⟨(runCandidate3 primitive 524288 s).property,
    safeCandidate3 primitive 524288 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_3

theorem trace_candidate_projection_4 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 163840 ≤ b "parameter3") (output : 163840 ≤ b "candidate_vmul_3") :
    Trace (NonAbsorbWideScore.model primitive) b candidate4.surfaceBody s
      (runCandidate4 primitive 163840 s).val := by
  have source : candidate4.surfaceBody = (widthCandidate4 163840).surfaceBody :=
    candidate4_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate4_exact.symm)
  rw [source]
  exact ⟨(runCandidate4 primitive 163840 s).property,
    safeCandidate4 primitive 163840 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_4

theorem trace_candidate_projection_5 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "parameter4") (output : 256 ≤ b "candidate_vmul_4") :
    Trace (NonAbsorbWideScore.model primitive) b candidate5.surfaceBody s
      (runCandidate5 primitive 256 s).val := by
  have source : candidate5.surfaceBody = (widthCandidate5 256).surfaceBody :=
    candidate5_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate5_exact.symm)
  rw [source]
  exact ⟨(runCandidate5 primitive 256 s).property,
    safeCandidate5 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_5

theorem trace_candidate_projection_6 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "candidate_vmul_4") (output : 256 ≤ b "candidate_vadd_1") :
    Trace (NonAbsorbWideScore.model primitive) b candidate6.surfaceBody s
      (runCandidate6 primitive 256 s).val := by
  have source : candidate6.surfaceBody = (widthCandidate6 256).surfaceBody :=
    candidate6_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate6_exact.symm)
  rw [source]
  exact ⟨(runCandidate6 primitive 256 s).property,
    safeCandidate6 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_6

theorem trace_candidate_projection_7 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 917504 ≤ b "parameter5") (output : 917504 ≤ b "candidate_vmul_5") :
    Trace (projectionModel primitive) b candidate7.surfaceBody s
      (runCandidate7 primitive 917504 s).val := by
  have source : candidate7.surfaceBody = (widthCandidate7 917504).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate7_exact.symm
  rw [source]
  exact ⟨(runCandidate7 primitive 917504 s).property,
    safeCandidate7 primitive 917504 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_7

theorem trace_candidate_projection_8 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 1048576 ≤ b "parameter6") (output : 1048576 ≤ b "candidate_vmul_6") :
    Trace (projectionModel primitive) b candidate8.surfaceBody s
      (runCandidate8 primitive 1048576 s).val := by
  have source : candidate8.surfaceBody = (widthCandidate8 1048576).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate8_exact.symm
  rw [source]
  exact ⟨(runCandidate8 primitive 1048576 s).property,
    safeCandidate8 primitive 1048576 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_8

theorem trace_candidate_projection_9 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 131072 ≤ b "candidate_vmul") (output : 131072 ≤ b "candidate_vto_copy") :
    Trace (NonAbsorbWideScore.model primitive) b candidate9.surfaceBody s
      (runCandidate9 primitive 131072 s).val := by
  have source : candidate9.surfaceBody = (widthCandidate9 131072).surfaceBody :=
    candidate9_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate9_exact.symm)
  rw [source]
  exact ⟨(runCandidate9 primitive 131072 s).property,
    safeCandidate9 primitive 131072 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_candidate_projection_9

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
