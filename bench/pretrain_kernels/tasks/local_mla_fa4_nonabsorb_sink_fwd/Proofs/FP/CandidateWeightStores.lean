import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate73OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateWeightStores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (FirstHeadRows bf fp weight16 model firstProbability)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability (FirstRows)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 10000000

private theorem firstSource :
    (widthCandidate62 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 341).take 5 := rfl

private theorem secondSource :
    (widthCandidate73 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 407).take 5 := rfl

attribute [local irreducible] runCandidate62 in
theorem first_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows = 131072) (read : 132096 ≤ limits "candidate_vsoftmax")
    (write : rows ≤ limits "candidate_vto_copy_25")
    (input : FirstRows s "candidate_vsoftmax" (fun i => fp (firstProbability i))) :
    ∃ t, Trace (model rest) limits (widthCandidate62 rows).surfaceBody s t ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j => bf (weight16 j)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_25" → t.mem r i = s.mem r i := by
  let next := runCandidate62 rest rows s
  exact ⟨next.val,
    ⟨next.property, safeCandidate62 rest rows s limits read fit.le write⟩,
    stageWordsCandidate62 rest rows s fit.ge input,
    fun r i outside => frameCandidate62 rest rows s r i (Or.inl outside)⟩

theorem first (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (read : 132096 ≤ limits "candidate_vsoftmax") (write : 131072 ≤ limits "candidate_vto_copy_25")
    (input : FirstRows s "candidate_vsoftmax" (fun i => fp (firstProbability i))) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 341).take 5) s t ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j => bf (weight16 j)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_25" → t.mem r i = s.mem r i := by
  rw [← firstSource]
  exact first_at rest limits s 131072 rfl read write input

attribute [local irreducible] runCandidate73 in
theorem second_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows = 131072) (read : 132096 ≤ limits "candidate_vsoftmax_1")
    (write : rows ≤ limits "candidate_vto_copy_29")
    (input : FirstRows s "candidate_vsoftmax_1" (fun i => fp (firstProbability i))) :
    ∃ t, Trace (model rest) limits (widthCandidate73 rows).surfaceBody s t ∧
      FirstHeadRows t "candidate_vto_copy_29" 8 (fun j => bf (weight16 j)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_29" → t.mem r i = s.mem r i := by
  let next := runCandidate73 rest rows s
  exact ⟨next.val,
    ⟨next.property, safeCandidate73 rest rows s limits read fit.le write⟩,
    stageWordsCandidate73 rest rows s fit.ge input,
    fun r i outside => frameCandidate73 rest rows s r i (Or.inl outside)⟩

theorem second (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (read : 132096 ≤ limits "candidate_vsoftmax_1") (write : 131072 ≤ limits "candidate_vto_copy_29")
    (input : FirstRows s "candidate_vsoftmax_1" (fun i => fp (firstProbability i))) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 407).take 5) s t ∧
      FirstHeadRows t "candidate_vto_copy_29" 8 (fun j => bf (weight16 j)) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_29" → t.mem r i = s.mem r i := by
  rw [← secondSource]
  exact second_at rest limits s 131072 rfl read write input

#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateWeightStores
