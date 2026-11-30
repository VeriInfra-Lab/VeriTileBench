import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runCandidate19 in
theorem traceCandidate19At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthCandidate19 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_5" → t.mem r q=s.mem r q) := by
  let t := runCandidate19 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate19 rest n s b c.candidate_vto_copy_7 c.candidate_vwhere_4 (nfit.trans c.candidate_vwhere_5)⟩,?_⟩
  · intro r q away
    exact frameCandidate19 rest n s r q (Or.inl away)

theorem traceCandidate19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageCandidate19.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_5" → t.mem r q=s.mem r q) := by
  rw [←widthCandidate19_exact]
  exact traceCandidate19At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceCandidate19

attribute [local irreducible] runCandidate20 in
theorem traceCandidate20At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤67108864) (copied : CandidateCopies 524288 s) :
    ∃ t, Trace (model rest) b (widthCandidate20 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_6" → t.mem r q=s.mem r q) ∧ (∀ j : Fin n, SignedBF16 ((t.mem "candidate_vwhere_6" j.val).read .bf16)) := by
  let t := runCandidate20 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate20 rest n s b c.candidate_vto_copy_7 c.candidate_vto_copy_5 (nfit.trans c.candidate_vwhere_6)⟩,?_,?_⟩
  · intro r q away
    exact frameCandidate20 rest n s r q (Or.inl away)
  · exact fun j=>maskCandidate rest n s j (copied ⟨_,by omega⟩)

theorem traceCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (copied : CandidateCopies 524288 s) :
    ∃ t, Trace (model rest) b stageCandidate20.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"candidate_vwhere_6" → t.mem r q=s.mem r q) ∧ (∀ j : Fin 67108864, SignedBF16 ((t.mem "candidate_vwhere_6" j.val).read .bf16)) := by
  rw [←widthCandidate20_exact]
  exact traceCandidate20At rest b c 67108864 s (Nat.le_refl _) copied

#axiomsClean traceCandidate20

attribute [local irreducible] runCandidate22 in
theorem traceCandidate22At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤3801088) (pos : 0<n) (done : (s.mem "candidate_vscatter_add_2" 0).read .bf16=store16 plus16) :
    ∃ t, Trace (model rest) b (widthCandidate22 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"out" → t.mem r q=s.mem r q) ∧ (t.mem "out" 0=Cell.mk .bf16 (store16 plus16)) := by
  let t := runCandidate22 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate22 rest n s b c.candidate_vscatter_add_2 (nfit.trans c.out)⟩,?_,?_⟩
  · intro r q away
    exact frameCandidate22 rest n s r q (Or.inl away)
  · exact headCandidate22 rest n pos s done

theorem traceCandidate22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (done : (s.mem "candidate_vscatter_add_2" 0).read .bf16=store16 plus16) :
    ∃ t, Trace (model rest) b stageCandidate22.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"out" → t.mem r q=s.mem r q) ∧ (t.mem "out" 0=Cell.mk .bf16 (store16 plus16)) := by
  rw [←widthCandidate22_exact]
  exact traceCandidate22At rest b c 3801088 s (Nat.le_refl _) (by decide) done

#axiomsClean traceCandidate22

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
