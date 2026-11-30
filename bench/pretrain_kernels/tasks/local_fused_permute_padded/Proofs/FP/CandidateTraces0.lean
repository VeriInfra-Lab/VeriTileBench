import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runCandidate4 in
theorem traceCandidate4At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate4 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_6" → t.mem r q=s.mem r q) := by
  let t := runCandidate4 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate4 rest n s b c.candidate_vscatter (nfit.trans c.candidate_vto_copy_6)⟩,?_⟩
  · intro r q away
    exact frameCandidate4 rest n s r q (Or.inl away)

theorem traceCandidate4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate4.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_6" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate4_exact]
  exact traceCandidate4At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate4

attribute [local irreducible] runCandidate5 in
theorem traceCandidate5At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate5 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_7" → t.mem r q=s.mem r q) := by
  let t := runCandidate5 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate5 rest n s b c.candidate_vto_copy_6 (nfit.trans c.candidate_vto_copy_7)⟩,?_⟩
  · intro r q away
    exact frameCandidate5 rest n s r q (Or.inl away)

theorem traceCandidate5 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate5.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_7" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate5_exact]
  exact traceCandidate5At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate5

attribute [local irreducible] runCandidate6 in
theorem traceCandidate6At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate6 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_8" → t.mem r q=s.mem r q) := by
  let t := runCandidate6 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate6 rest n s b c.candidate_vto_copy_7 (nfit.trans c.candidate_vto_copy_8)⟩,?_⟩
  · intro r q away
    exact frameCandidate6 rest n s r q (Or.inl away)

theorem traceCandidate6 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate6.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vto_copy_8" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate6_exact]
  exact traceCandidate6At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate6

attribute [local irreducible] runCandidate8 in
theorem traceCandidate8At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthCandidate8 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vadd_2" → t.mem r q=s.mem r q) := by
  let t := runCandidate8 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate8 rest n s b c.candidate_vsum_3 nfit (nfit.trans c.candidate_vadd_2)⟩,?_⟩
  · intro r q away
    exact frameCandidate8 rest n s r q (Or.inl away)

theorem traceCandidate8 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate8.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vadd_2" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate8_exact]
  exact traceCandidate8At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceCandidate8

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
