import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOriginal20 in
theorem traceOriginal20At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤1856) (pos : 0<n) (active : (s.mem "veq" 0).read .bool=Bool.true) :
    ∃ t, Trace (model rest) b (widthOriginal20 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vany_2" → t.mem r q=s.mem r q) ∧ (t.mem "vany_2" 0=Cell.mk .bool Bool.true) := by
  let t := runOriginal20 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal20 rest n s b c.veq nfit (nfit.trans c.vany_2)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal20 rest n s r q (Or.inl away)
  · exact headOriginal20 rest n pos s active

theorem traceOriginal20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (active : (s.mem "veq" 0).read .bool=Bool.true) :
    ∃ t, Trace (model rest) b stageOriginal20.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vany_2" → t.mem r q=s.mem r q) ∧ (t.mem "vany_2" 0=Cell.mk .bool Bool.true) := by
  rw [←widthOriginal20_exact]
  exact traceOriginal20At rest b c 1856 s (Nat.le_refl _) (by decide) active

#axiomsClean traceOriginal20

attribute [local irreducible] runOriginal21 in
theorem traceOriginal21At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤3801088) (pos : 0<n) (copied : OriginalCopiesAt 524288 s) :
    ∃ t, Trace (model rest) b (widthOriginal21 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vindex" → t.mem r q=s.mem r q) ∧ (t.mem "vindex" 0=Cell.mk .bf16 (store16 minus16)) := by
  let t := runOriginal21 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal21 rest n s b c.vsum_4 c.vto_copy_5 (nfit.trans c.vindex)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal21 rest n s r q (Or.inl away)
  · exact gatherOriginal rest n pos s copied

theorem traceOriginal21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (copied : OriginalCopiesAt 524288 s) :
    ∃ t, Trace (model rest) b stageOriginal21.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vindex" → t.mem r q=s.mem r q) ∧ (t.mem "vindex" 0=Cell.mk .bf16 (store16 minus16)) := by
  rw [←widthOriginal21_exact]
  exact traceOriginal21At rest b c 3801088 s (Nat.le_refl _) (by decide) copied

#axiomsClean traceOriginal21

attribute [local irreducible] runOriginal22 in
theorem traceOriginal22At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤3801088) (pos : 0<n) (active : (s.mem "vany_2" 0).read .bool=Bool.true) (gathered : (s.mem "vindex" 0).read .bf16=store16 minus16) :
    ∃ t, Trace (model rest) b (widthOriginal22 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_6" → t.mem r q=s.mem r q) ∧ (t.mem "vwhere_6" 0=Cell.mk .bf16 (store16 minus16)) := by
  let t := runOriginal22 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal22 rest n s b c.vany_2 c.vindex (nfit.trans c.vwhere_6)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal22 rest n s r q (Or.inl away)
  · exact headOriginal22 rest n pos s active gathered

theorem traceOriginal22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (active : (s.mem "vany_2" 0).read .bool=Bool.true) (gathered : (s.mem "vindex" 0).read .bf16=store16 minus16) :
    ∃ t, Trace (model rest) b stageOriginal22.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_6" → t.mem r q=s.mem r q) ∧ (t.mem "vwhere_6" 0=Cell.mk .bf16 (store16 minus16)) := by
  rw [←widthOriginal22_exact]
  exact traceOriginal22At rest b c 3801088 s (Nat.le_refl _) (by decide) active gathered

#axiomsClean traceOriginal22

attribute [local irreducible] runOriginal23 in
theorem traceOriginal23At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤3801088) (pos : 0<n) (gathered : (s.mem "vwhere_6" 0).read .bf16=store16 minus16) :
    ∃ t, Trace (model rest) b (widthOriginal23 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"out" → t.mem r q=s.mem r q) ∧ (t.mem "out" 0=Cell.mk .bf16 (store16 minus16)) := by
  let t := runOriginal23 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal23 rest n s b c.vwhere_6 (nfit.trans c.out)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal23 rest n s r q (Or.inl away)
  · exact headOriginal23 rest n pos s gathered

theorem traceOriginal23 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (gathered : (s.mem "vwhere_6" 0).read .bf16=store16 minus16) :
    ∃ t, Trace (model rest) b stageOriginal23.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"out" → t.mem r q=s.mem r q) ∧ (t.mem "out" 0=Cell.mk .bf16 (store16 minus16)) := by
  rw [←widthOriginal23_exact]
  exact traceOriginal23At rest b c 3801088 s (Nat.le_refl _) (by decide) gathered

#axiomsClean traceOriginal23

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
