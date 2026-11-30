import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety0
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety1
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety2
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety3
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety4
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety5
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Input
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Output
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.RankTail0
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.RankTail1
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Loop2
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Loop7
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Loop8
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Loop11

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 address address_bound)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

structure Caps (b : RegionName→Nat) : Prop where
  input0 : 524288 ≤ b "input0"
  parameter0 : 32768 ≤ b "parameter0"
  out : 524288 ≤ b "out"
  original_copy : 524288 ≤ b "vto_copy_1"
  vtopk_value : 256 ≤ b "candidate_vtopk_value"
  vtopk_index : 256 ≤ b "candidate_vtopk_index"
  vscatter : 32768 ≤ b "candidate_vscatter"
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
  vscatter_add : 526336 ≤ b "candidate_vscatter_add"
  vge : 32768 ≤ b "candidate_vge"
  vclamp_min : 32768 ≤ b "candidate_vclamp_min"
  vindex : 67108864 ≤ b "candidate_vindex"
  vto_copy_6 : 67108864 ≤ b "candidate_vto_copy_6"
  vwhere_3 : 67108864 ≤ b "candidate_vwhere_3"
  vsum_3 : 524288 ≤ b "candidate_vsum_3"
  vto_copy_7 : 524288 ≤ b "candidate_vto_copy_7"


def SourceZero (s : State Word) : Prop :=
  ∀ i : Nat, (s.mem "input0" i).read .real=negativeInput

def NegativeActivations (s : State Word) : Prop :=
  ∀ i : Fin 524288, (s.mem "candidate_vto_copy_1" i.val).read .bf16=store16 minus16

def SignedActivations (s : State Word) : Prop :=
  ∀ i : Fin 67108864, SignedBF16 ((s.mem "candidate_vwhere_2" i.val).read .bf16)

def PositiveScatter (s : State Word) : Prop :=
  ∀ i : Fin 526336, (s.mem "candidate_vscatter_add" i.val).read .bf16=store16 plus16

theorem stored_bf16 {s : State Word} {r : RegionName} {i : Nat} {w : Word}
    (cell : s.mem r i=Cell.mk .bf16 w) : (s.mem r i).read .bf16=w := by
  rw [cell]
  rfl

theorem stored_real {s : State Word} {r : RegionName} {i : Nat} {w : Word}
    (cell : s.mem r i=Cell.mk .real w) : (s.mem r i).read .real=w := by
  rw [cell]
  rfl

attribute [local irreducible] runCandidate4 in
theorem executeDense4At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vscatter") (dst : n ≤ b "candidate_vto_copy_2") :
    ∃ t, Trace (model rest) b (widthCandidate4 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_2" → t.mem r j=s.mem r j := by
  let t := runCandidate4 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate4 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate4 rest n s r j (Or.inl keep)⟩

theorem executeDense4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate4.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_2" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate4_exact] using executeDense4At rest b s 32768 c.vscatter c.vto_copy_2

attribute [local irreducible] runCandidate5 in
theorem executeDense5At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vto_copy_2") (dst : n ≤ b "candidate_vto_copy_3") :
    ∃ t, Trace (model rest) b (widthCandidate5 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_3" → t.mem r j=s.mem r j := by
  let t := runCandidate5 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate5 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate5 rest n s r j (Or.inl keep)⟩

theorem executeDense5 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate5.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_3" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate5_exact] using executeDense5At rest b s 32768 c.vto_copy_2 c.vto_copy_3

attribute [local irreducible] runCandidate6 in
theorem executeDense6At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vto_copy_3") (dst : n ≤ b "candidate_vto_copy_4") :
    ∃ t, Trace (model rest) b (widthCandidate6 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_4" → t.mem r j=s.mem r j := by
  let t := runCandidate6 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate6 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate6 rest n s r j (Or.inl keep)⟩

theorem executeDense6 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate6.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_4" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate6_exact] using executeDense6At rest b s 32768 c.vto_copy_3 c.vto_copy_4

attribute [local irreducible] runCandidate9 in
theorem executeDense9At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 128 ≤ b "candidate_vcumsum") (source1 : 128 ≤ b "candidate_vsum_2") (fit : n ≤ 128) (dst : n ≤ b "candidate_vsub") :
    ∃ t, Trace (model rest) b (widthCandidate9 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  let t := runCandidate9 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate9 rest n s b source0 source1 fit dst⟩,
    fun r j keep=>frameCandidate9 rest n s r j (Or.inl keep)⟩

theorem executeDense9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate9.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate9_exact] using executeDense9At rest b s 128 c.vcumsum c.vsum_2 (by decide) c.vsub

attribute [local irreducible] runCandidate10 in
theorem executeDense10At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vto_copy_3") (dst : n ≤ b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate10 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  let t := runCandidate10 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate10 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate10 rest n s r j (Or.inl keep)⟩

theorem executeDense10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate10.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vto_copy_5" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate10_exact] using executeDense10At rest b s 32768 c.vto_copy_3 c.vto_copy_5

attribute [local irreducible] runCandidate12 in
theorem executeDense12At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vcumsum_1") (dst : n ≤ b "candidate_vsub_1") :
    ∃ t, Trace (model rest) b (widthCandidate12 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  let t := runCandidate12 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate12 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate12 rest n s r j (Or.inl keep)⟩

theorem executeDense12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate12.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vsub_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate12_exact] using executeDense12At rest b s 32768 c.vcumsum_1 c.vsub_1

attribute [local irreducible] runCandidate13 in
theorem executeDense13At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vsub_1") (source1 : 128 ≤ b "candidate_vsub") (dst : n ≤ b "candidate_vadd") :
    ∃ t, Trace (model rest) b (widthCandidate13 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  let t := runCandidate13 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate13 rest n s b source0 source1 dst⟩,
    fun r j keep=>frameCandidate13 rest n s r j (Or.inl keep)⟩

theorem executeDense13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate13.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vadd" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate13_exact] using executeDense13At rest b s 32768 c.vsub_1 c.vsub c.vadd

attribute [local irreducible] runCandidate14 in
theorem executeDense14At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vto_copy_3") (source1 : 32768 ≤ b "candidate_vadd") (dst : n ≤ b "candidate_vwhere") :
    ∃ t, Trace (model rest) b (widthCandidate14 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  let t := runCandidate14 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate14 rest n s b source0 source1 dst⟩,
    fun r j keep=>frameCandidate14 rest n s r j (Or.inl keep)⟩

theorem executeDense14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate14.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate14_exact] using executeDense14At rest b s 32768 c.vto_copy_3 c.vadd c.vwhere

attribute [local irreducible] runCandidate15 in
theorem executeDense15At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vto_copy_3") (source1 : 32768 ≤ b "candidate_vwhere") (dst : n ≤ b "candidate_vwhere_1") :
    ∃ t, Trace (model rest) b (widthCandidate15 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  let t := runCandidate15 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate15 rest n s b source0 source1 dst⟩,
    fun r j keep=>frameCandidate15 rest n s r j (Or.inl keep)⟩

theorem executeDense15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate15.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vwhere_1" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate15_exact] using executeDense15At rest b s 32768 c.vto_copy_3 c.vwhere c.vwhere_1

attribute [local irreducible] runCandidate18 in
theorem executeDense18At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vwhere") (dst : n ≤ b "candidate_vge") :
    ∃ t, Trace (model rest) b (widthCandidate18 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  let t := runCandidate18 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate18 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate18 rest n s r j (Or.inl keep)⟩

theorem executeDense18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate18.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vge" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate18_exact] using executeDense18At rest b s 32768 c.vwhere c.vge

attribute [local irreducible] runCandidate19 in
theorem executeDense19At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (source0 : 32768 ≤ b "candidate_vwhere") (dst : n ≤ b "candidate_vclamp_min") :
    ∃ t, Trace (model rest) b (widthCandidate19 n).surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  let t := runCandidate19 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate19 rest n s b source0 dst⟩,
    fun r j keep=>frameCandidate19 rest n s r j (Or.inl keep)⟩

theorem executeDense19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageCandidate19.surfaceBody s t ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vclamp_min" → t.mem r j=s.mem r j := by
  simpa only [widthCandidate19_exact] using executeDense19At rest b s 32768 c.vwhere c.vclamp_min

end
end VeriTile.Triton.FP.FusedPermutePair
