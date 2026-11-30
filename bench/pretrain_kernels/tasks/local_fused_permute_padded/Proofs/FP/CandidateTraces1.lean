import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runCandidate9 in
theorem traceCandidate9At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthCandidate9 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_3" → t.mem r q=s.mem r q) := by
  let t := runCandidate9 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate9 rest n s b c.candidate_vadd_2 nfit (nfit.trans c.candidate_vsub_3)⟩,?_⟩
  · intro r q away
    exact frameCandidate9 rest n s r q (Or.inl away)

theorem traceCandidate9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate9.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_3" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate9_exact]
  exact traceCandidate9At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceCandidate9

attribute [local irreducible] runCandidate10 in
theorem traceCandidate10At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthCandidate10 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vfloor_divide_1" → t.mem r q=s.mem r q) := by
  let t := runCandidate10 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate10 rest n s b c.candidate_vsub_3 nfit (nfit.trans c.candidate_vfloor_divide_1)⟩,?_⟩
  · intro r q away
    exact frameCandidate10 rest n s r q (Or.inl away)

theorem traceCandidate10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate10.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vfloor_divide_1" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate10_exact]
  exact traceCandidate10At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceCandidate10

attribute [local irreducible] runCandidate11 in
theorem traceCandidate11At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthCandidate11 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vmul_1" → t.mem r q=s.mem r q) := by
  let t := runCandidate11 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate11 rest n s b c.candidate_vfloor_divide_1 nfit (nfit.trans c.candidate_vmul_1)⟩,?_⟩
  · intro r q away
    exact frameCandidate11 rest n s r q (Or.inl away)

theorem traceCandidate11 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate11.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vmul_1" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate11_exact]
  exact traceCandidate11At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceCandidate11

attribute [local irreducible] runCandidate13 in
theorem traceCandidate13At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthCandidate13 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_4" → t.mem r q=s.mem r q) := by
  let t := runCandidate13 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate13 rest n s b c.candidate_vcumsum_2 c.candidate_vmul_1 nfit (nfit.trans c.candidate_vsub_4)⟩,?_⟩
  · intro r q away
    exact frameCandidate13 rest n s r q (Or.inl away)

theorem traceCandidate13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vsub_4" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate13_exact]
  exact traceCandidate13At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceCandidate13

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
