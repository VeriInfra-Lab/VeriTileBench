import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOriginal15 in
theorem traceOriginal15At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768) (pos : 0<n) (lo : (s.mem "vsub_5" 0).read .int=0) (hi : (s.mem "vsub_4" 0).read .int=0) :
    ∃ t, Trace (model rest) b (widthOriginal15 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vadd_3" → t.mem r q=s.mem r q) ∧ (t.mem "vadd_3" 0=Cell.mk .int 0) := by
  let t := runOriginal15 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal15 rest n s b c.vsub_5 c.vsub_4 (nfit.trans c.vadd_3)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal15 rest n s r q (Or.inl away)
  · exact headOriginal15 rest n pos s lo hi

theorem traceOriginal15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (lo : (s.mem "vsub_5" 0).read .int=0) (hi : (s.mem "vsub_4" 0).read .int=0) :
    ∃ t, Trace (model rest) b stageOriginal15.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vadd_3" → t.mem r q=s.mem r q) ∧ (t.mem "vadd_3" 0=Cell.mk .int 0) := by
  rw [←widthOriginal15_exact]
  exact traceOriginal15At rest b c 32768 s (Nat.le_refl _) (by decide) lo hi

#axiomsClean traceOriginal15

attribute [local irreducible] runOriginal16 in
theorem traceOriginal16At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768) (pos : 0<n) (active : (s.mem "vscatter" 0).read .bool=Bool.true) (zero : (s.mem "vadd_3" 0).read .int=0) :
    ∃ t, Trace (model rest) b (widthOriginal16 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_4" → t.mem r q=s.mem r q) ∧ (t.mem "vwhere_4" 0=Cell.mk .int 0) := by
  let t := runOriginal16 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal16 rest n s b c.vscatter c.vadd_3 (nfit.trans c.vwhere_4)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal16 rest n s r q (Or.inl away)
  · exact headOriginal16 rest n pos s active zero

theorem traceOriginal16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (active : (s.mem "vscatter" 0).read .bool=Bool.true) (zero : (s.mem "vadd_3" 0).read .int=0) :
    ∃ t, Trace (model rest) b stageOriginal16.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_4" → t.mem r q=s.mem r q) ∧ (t.mem "vwhere_4" 0=Cell.mk .int 0) := by
  rw [←widthOriginal16_exact]
  exact traceOriginal16At rest b c 32768 s (Nat.le_refl _) (by decide) active zero

#axiomsClean traceOriginal16

attribute [local irreducible] runOriginal17 in
theorem traceOriginal17At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤60817408) (pos : 0<n) (zero : (s.mem "vwhere_4" 0).read .int=0) :
    ∃ t, Trace (model rest) b (widthOriginal17 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"veq" → t.mem r q=s.mem r q) ∧ (t.mem "veq" 0=Cell.mk .bool Bool.true) := by
  let t := runOriginal17 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal17 rest n s b c.vwhere_4 (nfit.trans c.veq)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal17 rest n s r q (Or.inl away)
  · exact headOriginal17 rest n pos s zero

theorem traceOriginal17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (zero : (s.mem "vwhere_4" 0).read .int=0) :
    ∃ t, Trace (model rest) b stageOriginal17.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"veq" → t.mem r q=s.mem r q) ∧ (t.mem "veq" 0=Cell.mk .bool Bool.true) := by
  rw [←widthOriginal17_exact]
  exact traceOriginal17At rest b c 60817408 s (Nat.le_refl _) (by decide) zero

#axiomsClean traceOriginal17

attribute [local irreducible] runOriginal18 in
theorem traceOriginal18At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤60817408)  :
    ∃ t, Trace (model rest) b (widthOriginal18 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_5" → t.mem r q=s.mem r q) := by
  let t := runOriginal18 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal18 rest n s b c.veq (nfit.trans c.vwhere_5)⟩,?_⟩
  · intro r q away
    exact frameOriginal18 rest n s r q (Or.inl away)

theorem traceOriginal18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal18.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vwhere_5" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal18_exact]
  exact traceOriginal18At rest b c 60817408 s (Nat.le_refl _)

#axiomsClean traceOriginal18

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
