import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Data

namespace VeriTile.Triton.FP.FusedWeightedPair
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
  vcumsum : 128 ≤ b "candidate_vcumsum"
  vsub : 128 ≤ b "candidate_vsub"
  vto_copy_5 : 32768 ≤ b "candidate_vto_copy_5"
  vcumsum_1 : 32768 ≤ b "candidate_vcumsum_1"
  vsub_1 : 32768 ≤ b "candidate_vsub_1"
  vadd : 32768 ≤ b "candidate_vadd"
  vwhere : 32768 ≤ b "candidate_vwhere"
  vwhere_1 : 32768 ≤ b "candidate_vwhere_1"
  vwhere_2 : 67108864 ≤ b "candidate_vwhere_2"
  vscatter_add : 3147776 ≤ b "candidate_vscatter_add"
  vge : 32768 ≤ b "candidate_vge"
  vclamp_min : 32768 ≤ b "candidate_vclamp_min"
  vindex : 67108864 ≤ b "candidate_vindex"
  vto_copy_6 : 67108864 ≤ b "candidate_vto_copy_6"
  vwhere_4 : 67108864 ≤ b "candidate_vwhere_4"
  vto_copy_7 : 32768 ≤ b "candidate_vto_copy_7"
  vmul : 67108864 ≤ b "candidate_vmul"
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

attribute [local irreducible] runCandidate12 in
theorem executeDense12At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vsum_2") (fit : n≤128) (cap : n≤b "candidate_vsub") :
    ∃ t, Trace (model rest) b (widthCandidate12 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  let t := runCandidate12 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate12 rest n s b src0 src1 fit cap⟩,
    fun r j keep=>frameCandidate12 rest n s r j (Or.inl keep)⟩

theorem executeDense12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate12.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate12_exact] using
    executeDense12At rest b s 128 c.vcumsum c.vsum_2 (by decide) c.vsub

attribute [local irreducible] runCandidate13 in
theorem executeDense13At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (cap : n≤b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate13 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  let t := runCandidate13 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate13 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate13 rest n s r j (Or.inl keep)⟩

theorem executeDense13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate13_exact] using
    executeDense13At rest b s 32768 c.vto_copy_3 c.vto_copy_5

attribute [local irreducible] runCandidate15 in
theorem executeDense15At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vcumsum_1") (cap : n≤b "candidate_vsub_1") :
    ∃ t, Trace (model rest) b (widthCandidate15 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  let t := runCandidate15 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate15 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate15 rest n s r j (Or.inl keep)⟩

theorem executeDense15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate15.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate15_exact] using
    executeDense15At rest b s 32768 c.vcumsum_1 c.vsub_1

attribute [local irreducible] runCandidate16 in
theorem executeDense16At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vsub_1") (src1 : 128≤b "candidate_vsub") (cap : n≤b "candidate_vadd") :
    ∃ t, Trace (model rest) b (widthCandidate16 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  let t := runCandidate16 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate16 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate16 rest n s r j (Or.inl keep)⟩

theorem executeDense16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate16.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate16_exact] using
    executeDense16At rest b s 32768 c.vsub_1 c.vsub c.vadd

attribute [local irreducible] runCandidate17 in
theorem executeDense17At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (src1 : 32768≤b "candidate_vadd") (cap : n≤b "candidate_vwhere") :
    ∃ t, Trace (model rest) b (widthCandidate17 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  let t := runCandidate17 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate17 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate17 rest n s r j (Or.inl keep)⟩

theorem executeDense17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate17_exact] using
    executeDense17At rest b s 32768 c.vto_copy_3 c.vadd c.vwhere

attribute [local irreducible] runCandidate18 in
theorem executeDense18At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vto_copy_3") (src1 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vwhere_1") :
    ∃ t, Trace (model rest) b (widthCandidate18 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  let t := runCandidate18 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate18 rest n s b src0 src1 cap⟩,
    fun r j keep=>frameCandidate18 rest n s r j (Or.inl keep)⟩

theorem executeDense18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate18.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate18_exact] using
    executeDense18At rest b s 32768 c.vto_copy_3 c.vwhere c.vwhere_1

attribute [local irreducible] runCandidate21 in
theorem executeDense21At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vge") :
    ∃ t, Trace (model rest) b (widthCandidate21 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  let t := runCandidate21 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate21 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate21 rest n s r j (Or.inl keep)⟩

theorem executeDense21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate21.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate21_exact] using
    executeDense21At rest b s 32768 c.vwhere c.vge

attribute [local irreducible] runCandidate22 in
theorem executeDense22At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vwhere") (cap : n≤b "candidate_vclamp_min") :
    ∃ t, Trace (model rest) b (widthCandidate22 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  let t := runCandidate22 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate22 rest n s b src0 cap⟩,
    fun r j keep=>frameCandidate22 rest n s r j (Or.inl keep)⟩

theorem executeDense22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate22.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate22_exact] using
    executeDense22At rest b s 32768 c.vwhere c.vclamp_min

end
end VeriTile.Triton.FP.FusedWeightedPair
