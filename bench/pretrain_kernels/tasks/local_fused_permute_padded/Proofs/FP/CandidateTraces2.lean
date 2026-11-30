import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runCandidate14 in
theorem traceCandidate14At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate14 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_9" → t.mem r q=s.mem r q) := by
  let t := runCandidate14 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate14 rest n s b c.candidate_vto_copy_7 (nfit.trans c.candidate_vto_copy_9)⟩,?_⟩
  · intro r q away
    exact frameCandidate14 rest n s r q (Or.inl away)

theorem traceCandidate14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate14.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_9" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate14_exact]
  exact traceCandidate14At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate14

attribute [local irreducible] runCandidate16 in
theorem traceCandidate16At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate16 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_5" → t.mem r q=s.mem r q) := by
  let t := runCandidate16 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate16 rest n s b c.candidate_vcumsum_3 (nfit.trans c.candidate_vsub_5)⟩,?_⟩
  · intro r q away
    exact frameCandidate16 rest n s r q (Or.inl away)

theorem traceCandidate16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate16.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_5" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate16_exact]
  exact traceCandidate16At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate16

attribute [local irreducible] runCandidate17 in
theorem traceCandidate17At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate17 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vadd_3" → t.mem r q=s.mem r q) := by
  let t := runCandidate17 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate17 rest n s b c.candidate_vsub_5 c.candidate_vsub_4 (nfit.trans c.candidate_vadd_3)⟩,?_⟩
  · intro r q away
    exact frameCandidate17 rest n s r q (Or.inl away)

theorem traceCandidate17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vadd_3" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate17_exact]
  exact traceCandidate17At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate17

attribute [local irreducible] runCandidate18 in
theorem traceCandidate18At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate18 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_4" → t.mem r q=s.mem r q) := by
  let t := runCandidate18 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate18 rest n s b c.candidate_vto_copy_7 c.candidate_vadd_3 (nfit.trans c.candidate_vwhere_4)⟩,?_⟩
  · intro r q away
    exact frameCandidate18 rest n s r q (Or.inl away)

theorem traceCandidate18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate18.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_4" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate18_exact]
  exact traceCandidate18At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate18

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
