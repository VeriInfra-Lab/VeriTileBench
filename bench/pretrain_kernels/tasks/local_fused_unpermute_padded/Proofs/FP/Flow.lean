import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Data

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

structure Caps (b : RegionName→Nat) : Prop where
  input0 : 524288 ≤ b "input0"
  parameter0 : 32768 ≤ b "parameter0"
  out : 524288 ≤ b "out"
  original_copy : 524288 ≤ b "vto_copy_1"
  vtopk_value : 1536 ≤ b "candidate_vtopk_value"
  vtopk_index : 1536 ≤ b "candidate_vtopk_index"
  vscatter : 32768 ≤ b "candidate_vscatter"
  vsoftmax : 1536 ≤ b "candidate_vsoftmax"
  vscatter_1 : 32768 ≤ b "candidate_vscatter_1"
  vto_copy : 32768 ≤ b "candidate_vto_copy"
  vto_copy_1 : 524288 ≤ b "candidate_vto_copy_1"
  vto_copy_2 : 32768 ≤ b "candidate_vto_copy_2"
  vto_copy_3 : 32768 ≤ b "candidate_vto_copy_3"
  vto_copy_4 : 32768 ≤ b "candidate_vto_copy_4"
  vsum_2 : 128 ≤ b "candidate_vsum_2"
  vadd : 128 ≤ b "candidate_vadd"
  vsub : 128 ≤ b "candidate_vsub"
  vfloor_divide : 128 ≤ b "candidate_vfloor_divide"
  vmul : 128 ≤ b "candidate_vmul"
  vcumsum : 128 ≤ b "candidate_vcumsum"
  vsub_1 : 128 ≤ b "candidate_vsub_1"
  vto_copy_5 : 32768 ≤ b "candidate_vto_copy_5"
  vcumsum_1 : 32768 ≤ b "candidate_vcumsum_1"
  vsub_2 : 32768 ≤ b "candidate_vsub_2"
  vadd_1 : 32768 ≤ b "candidate_vadd_1"
  vwhere : 32768 ≤ b "candidate_vwhere"
  vwhere_1 : 32768 ≤ b "candidate_vwhere_1"
  vwhere_2 : 67108864 ≤ b "candidate_vwhere_2"
  vscatter_add : 4458496 ≤ b "candidate_vscatter_add"
  vge : 32768 ≤ b "candidate_vge"
  vclamp_min : 32768 ≤ b "candidate_vclamp_min"
  vindex : 67108864 ≤ b "candidate_vindex"
  vto_copy_6 : 67108864 ≤ b "candidate_vto_copy_6"
  vwhere_4 : 67108864 ≤ b "candidate_vwhere_4"
  vto_copy_7 : 32768 ≤ b "candidate_vto_copy_7"
  vmul_1 : 67108864 ≤ b "candidate_vmul_1"
  vsum_3 : 524288 ≤ b "candidate_vsum_3"
  vto_copy_8 : 524288 ≤ b "candidate_vto_copy_8"

attribute [local irreducible] runCandidate7 in
theorem executeDense7At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vscatter") (cap : n≤b "candidate_vto_copy_2") :
    ∃ t, Trace (model rest) b (widthCandidate7 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_2" → t.mem r j=s.mem r j := by
  let t := runCandidate7 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate7 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate7 rest n s r j (Or.inl keep)⟩

theorem executeDense7 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate7.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_2" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate7_exact] using
    executeDense7At rest b s 32768 c.vscatter c.vto_copy_2

attribute [local irreducible] runCandidate8 in
theorem executeDense8At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_2") (cap : n≤b "candidate_vto_copy_3") :
    ∃ t, Trace (model rest) b (widthCandidate8 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_3" → t.mem r j=s.mem r j := by
  let t := runCandidate8 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate8 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate8 rest n s r j (Or.inl keep)⟩

theorem executeDense8 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate8.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_3" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate8_exact] using
    executeDense8At rest b s 32768 c.vto_copy_2 c.vto_copy_3

attribute [local irreducible] runCandidate9 in
theorem executeDense9At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (cap : n≤b "candidate_vto_copy_4") :
    ∃ t, Trace (model rest) b (widthCandidate9 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_4" → t.mem r j=s.mem r j := by
  let t := runCandidate9 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate9 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate9 rest n s r j (Or.inl keep)⟩

theorem executeDense9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate9.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_4" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate9_exact] using
    executeDense9At rest b s 32768 c.vto_copy_3 c.vto_copy_4

attribute [local irreducible] runCandidate11 in
theorem executeDense11At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vsum_2") (fit : n≤128) (cap : n≤b "candidate_vadd") :
    ∃ t, Trace (model rest) b (widthCandidate11 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  let t := runCandidate11 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate11 rest n s b src0 fit cap⟩,
    fun r j keep=>frameCandidate11 rest n s r j (Or.inl keep)⟩

theorem executeDense11 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate11.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate11_exact] using
    executeDense11At rest b s 128 c.vsum_2 (by decide) c.vadd

attribute [local irreducible] runCandidate12 in
theorem executeDense12At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vadd") (fit : n≤128) (cap : n≤b "candidate_vsub") :
    ∃ t, Trace (model rest) b (widthCandidate12 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  let t := runCandidate12 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate12 rest n s b src0 fit cap⟩,
    fun r j keep=>frameCandidate12 rest n s r j (Or.inl keep)⟩

theorem executeDense12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate12.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate12_exact] using
    executeDense12At rest b s 128 c.vadd (by decide) c.vsub

attribute [local irreducible] runCandidate13 in
theorem executeDense13At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vsub") (fit : n≤128) (cap : n≤b "candidate_vfloor_divide") :
    ∃ t, Trace (model rest) b (widthCandidate13 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vfloor_divide" → t.mem r j=s.mem r j := by
  let t := runCandidate13 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate13 rest n s b src0 fit cap⟩,
    fun r j keep=>frameCandidate13 rest n s r j (Or.inl keep)⟩

theorem executeDense13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vfloor_divide" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate13_exact] using
    executeDense13At rest b s 128 c.vsub (by decide) c.vfloor_divide

attribute [local irreducible] runCandidate14 in
theorem executeDense14At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vfloor_divide") (fit : n≤128) (cap : n≤b "candidate_vmul") :
    ∃ t, Trace (model rest) b (widthCandidate14 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vmul" → t.mem r j=s.mem r j := by
  let t := runCandidate14 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate14 rest n s b src0 fit cap⟩,
    fun r j keep=>frameCandidate14 rest n s r j (Or.inl keep)⟩

theorem executeDense14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate14.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vmul" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate14_exact] using
    executeDense14At rest b s 128 c.vfloor_divide (by decide) c.vmul

attribute [local irreducible] runCandidate16 in
theorem executeDense16At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vmul") (fit : n≤128) (cap : n≤b "candidate_vsub_1") :
    ∃ t, Trace (model rest) b (widthCandidate16 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  let t := runCandidate16 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate16 rest n s b src0 src1 fit cap⟩,
    fun r j keep=>frameCandidate16 rest n s r j (Or.inl keep)⟩

theorem executeDense16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate16.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate16_exact] using
    executeDense16At rest b s 128 c.vcumsum c.vmul (by decide) c.vsub_1

attribute [local irreducible] runCandidate17 in
theorem executeDense17At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (cap : n≤b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate17 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  let t := runCandidate17 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate17 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate17 rest n s r j (Or.inl keep)⟩

theorem executeDense17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate17_exact] using
    executeDense17At rest b s 32768 c.vto_copy_3 c.vto_copy_5

attribute [local irreducible] runCandidate19 in
theorem executeDense19At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vcumsum_1") (cap : n≤b "candidate_vsub_2") :
    ∃ t, Trace (model rest) b (widthCandidate19 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_2" → t.mem r j=s.mem r j := by
  let t := runCandidate19 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate19 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate19 rest n s r j (Or.inl keep)⟩

theorem executeDense19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate19.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_2" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate19_exact] using
    executeDense19At rest b s 32768 c.vcumsum_1 c.vsub_2

attribute [local irreducible] runCandidate20 in
theorem executeDense20At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vsub_2") (src1 : 128≤b "candidate_vsub_1") (cap : n≤b "candidate_vadd_1") :
    ∃ t, Trace (model rest) b (widthCandidate20 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd_1" → t.mem r j=s.mem r j := by
  let t := runCandidate20 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate20 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate20 rest n s r j (Or.inl keep)⟩

theorem executeDense20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate20.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate20_exact] using
    executeDense20At rest b s 32768 c.vsub_2 c.vsub_1 c.vadd_1

attribute [local irreducible] runCandidate21 in
theorem executeDense21At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (src1 : 32768≤b "candidate_vadd_1") (cap : n≤b "candidate_vwhere") :
    ∃ t, Trace (model rest) b (widthCandidate21 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  let t := runCandidate21 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate21 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate21 rest n s r j (Or.inl keep)⟩

theorem executeDense21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate21.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate21_exact] using
    executeDense21At rest b s 32768 c.vto_copy_3 c.vadd_1 c.vwhere

attribute [local irreducible] runCandidate22 in
theorem executeDense22At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (src1 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vwhere_1") :
    ∃ t, Trace (model rest) b (widthCandidate22 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  let t := runCandidate22 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate22 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate22 rest n s r j (Or.inl keep)⟩

theorem executeDense22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate22.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate22_exact] using
    executeDense22At rest b s 32768 c.vto_copy_3 c.vwhere c.vwhere_1

attribute [local irreducible] runCandidate25 in
theorem executeDense25At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vge") :
    ∃ t, Trace (model rest) b (widthCandidate25 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  let t := runCandidate25 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate25 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate25 rest n s r j (Or.inl keep)⟩

theorem executeDense25 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate25.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate25_exact] using
    executeDense25At rest b s 32768 c.vwhere c.vge

attribute [local irreducible] runCandidate26 in
theorem executeDense26At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vclamp_min") :
    ∃ t, Trace (model rest) b (widthCandidate26 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  let t := runCandidate26 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate26 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate26 rest n s r j (Or.inl keep)⟩

theorem executeDense26 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate26.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate26_exact] using
    executeDense26At rest b s 32768 c.vwhere c.vclamp_min

end
end VeriTile.Triton.FP.FusedUnpermutePair
