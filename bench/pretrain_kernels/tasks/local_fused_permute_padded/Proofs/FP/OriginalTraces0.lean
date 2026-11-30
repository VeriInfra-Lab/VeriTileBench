import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOriginal4 in
theorem traceOriginal4At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768)  :
    ∃ t, Trace (model rest) b (widthOriginal4 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vto_copy_6" → t.mem r q=s.mem r q) := by
  let t := runOriginal4 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal4 rest n s b c.vscatter (nfit.trans c.vto_copy_6)⟩,?_⟩
  · intro r q away
    exact frameOriginal4 rest n s r q (Or.inl away)

theorem traceOriginal4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal4.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vto_copy_6" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal4_exact]
  exact traceOriginal4At rest b c 32768 s (Nat.le_refl _)

#axiomsClean traceOriginal4

attribute [local irreducible] runOriginal6 in
theorem traceOriginal6At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthOriginal6 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vadd_2" → t.mem r q=s.mem r q) := by
  let t := runOriginal6 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal6 rest n s b c.vsum_3 nfit (nfit.trans c.vadd_2)⟩,?_⟩
  · intro r q away
    exact frameOriginal6 rest n s r q (Or.inl away)

theorem traceOriginal6 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal6.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vadd_2" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal6_exact]
  exact traceOriginal6At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceOriginal6

attribute [local irreducible] runOriginal7 in
theorem traceOriginal7At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthOriginal7 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_3" → t.mem r q=s.mem r q) := by
  let t := runOriginal7 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal7 rest n s b c.vadd_2 nfit (nfit.trans c.vsub_3)⟩,?_⟩
  · intro r q away
    exact frameOriginal7 rest n s r q (Or.inl away)

theorem traceOriginal7 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal7.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_3" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal7_exact]
  exact traceOriginal7At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceOriginal7

attribute [local irreducible] runOriginal8 in
theorem traceOriginal8At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthOriginal8 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vfloor_divide_1" → t.mem r q=s.mem r q) := by
  let t := runOriginal8 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal8 rest n s b c.vsub_3 nfit (nfit.trans c.vfloor_divide_1)⟩,?_⟩
  · intro r q away
    exact frameOriginal8 rest n s r q (Or.inl away)

theorem traceOriginal8 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal8.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vfloor_divide_1" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal8_exact]
  exact traceOriginal8At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceOriginal8

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
