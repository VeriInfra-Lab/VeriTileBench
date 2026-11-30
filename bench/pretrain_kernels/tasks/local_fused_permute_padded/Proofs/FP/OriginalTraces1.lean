import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 SignedBF16)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOriginal9 in
theorem traceOriginal9At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128)  :
    ∃ t, Trace (model rest) b (widthOriginal9 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vmul_1" → t.mem r q=s.mem r q) := by
  let t := runOriginal9 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal9 rest n s b c.vfloor_divide_1 nfit (nfit.trans c.vmul_1)⟩,?_⟩
  · intro r q away
    exact frameOriginal9 rest n s r q (Or.inl away)

theorem traceOriginal9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b stageOriginal9.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vmul_1" → t.mem r q=s.mem r q) := by
  rw [←widthOriginal9_exact]
  exact traceOriginal9At rest b c 128 s (Nat.le_refl _)

#axiomsClean traceOriginal9

attribute [local irreducible] runOriginal11 in
theorem traceOriginal11At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤128) (pos : 0<n) (w : Int) (c0 : (s.mem "vcumsum_2" 0).read .int=w) (c1 : (s.mem "vmul_1" 0).read .int=w) :
    ∃ t, Trace (model rest) b (widthOriginal11 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_4" → t.mem r q=s.mem r q) ∧ (t.mem "vsub_4" 0=Cell.mk .int 0) := by
  let t := runOriginal11 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal11 rest n s b c.vcumsum_2 c.vmul_1 nfit (nfit.trans c.vsub_4)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal11 rest n s r q (Or.inl away)
  · exact headOriginal11 rest n pos s w c0 c1

theorem traceOriginal11 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (w : Int) (c0 : (s.mem "vcumsum_2" 0).read .int=w) (c1 : (s.mem "vmul_1" 0).read .int=w) :
    ∃ t, Trace (model rest) b stageOriginal11.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_4" → t.mem r q=s.mem r q) ∧ (t.mem "vsub_4" 0=Cell.mk .int 0) := by
  rw [←widthOriginal11_exact]
  exact traceOriginal11At rest b c 128 s (Nat.le_refl _) (by decide) w c0 c1

#axiomsClean traceOriginal11

attribute [local irreducible] runOriginal12 in
theorem traceOriginal12At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768) (pos : 0<n) (active : (s.mem "vscatter" 0).read .bool=Bool.true) :
    ∃ t, Trace (model rest) b (widthOriginal12 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vto_copy_7" → t.mem r q=s.mem r q) ∧ (t.mem "vto_copy_7" 0=Cell.mk .int 1) := by
  let t := runOriginal12 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal12 rest n s b c.vscatter (nfit.trans c.vto_copy_7)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal12 rest n s r q (Or.inl away)
  · exact headOriginal12 rest n pos s active

theorem traceOriginal12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (active : (s.mem "vscatter" 0).read .bool=Bool.true) :
    ∃ t, Trace (model rest) b stageOriginal12.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vto_copy_7" → t.mem r q=s.mem r q) ∧ (t.mem "vto_copy_7" 0=Cell.mk .int 1) := by
  rw [←widthOriginal12_exact]
  exact traceOriginal12At rest b c 32768 s (Nat.le_refl _) (by decide) active

#axiomsClean traceOriginal12

attribute [local irreducible] runOriginal14 in
theorem traceOriginal14At (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (n : Nat) (s : State Word) (nfit : n≤32768) (pos : 0<n) (one : (s.mem "vcumsum_3" 0).read .int=1) :
    ∃ t, Trace (model rest) b (widthOriginal14 n).surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_5" → t.mem r q=s.mem r q) ∧ (t.mem "vsub_5" 0=Cell.mk .int 0) := by
  let t := runOriginal14 rest n s
  refine ⟨t.val,⟨t.property,safeOriginal14 rest n s b c.vcumsum_3 (nfit.trans c.vsub_5)⟩,?_,?_⟩
  · intro r q away
    exact frameOriginal14 rest n s r q (Or.inl away)
  · exact headOriginal14 rest n pos s one

theorem traceOriginal14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s : State Word) (one : (s.mem "vcumsum_3" 0).read .int=1) :
    ∃ t, Trace (model rest) b stageOriginal14.surfaceBody s t ∧
      (∀ (r : RegionName) (q : Nat), r≠"vsub_5" → t.mem r q=s.mem r q) ∧ (t.mem "vsub_5" 0=Cell.mk .int 0) := by
  rw [←widthOriginal14_exact]
  exact traceOriginal14At rest b c 32768 s (Nat.le_refl _) (by decide) one

#axiomsClean traceOriginal14

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
