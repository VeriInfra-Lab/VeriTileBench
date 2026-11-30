import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.PackedHeadBlock
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceHeadConcat

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open ConcatIndex (Offset)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := ProjectionPrefix.bounds

private def component (divisor count stride : Nat) : Offset :=
  .scale (.modulo (.divide .lane divisor) count) stride

private def lowLane : Offset := .modulo .lane 256

private def headOffset (rowStride headStride : Nat) : Offset :=
  let plane := Offset.combine
    (.combine (component 256 128 rowStride) (component 32768 8 headStride))
    (.subtract lowLane 0)
  .combine (.scale (.modulo (.divide plane rowStride) 128) rowStride)
    (.modulo plane rowStride)

private def singletonRotary : Offset :=
  .modulo (.subtract lowLane 192) 64

private def query : PackedHeadBlock.Layout :=
  ⟨"r72_z", "r72_value", ⟨"vmm_1"⟩, ⟨"vcat_4"⟩, ⟨"vcat_6"⟩, headOffset 2048 256,
    .combine (.combine (component 32768 8 8192) (component 256 128 64)) singletonRotary,
    by decide⟩

private def key : PackedHeadBlock.Layout :=
  ⟨"r73_z", "r73_value", ⟨"vmm_3"⟩, ⟨"vcat_5"⟩, ⟨"vcat_7"⟩, headOffset 3584 448,
    .combine (component 256 128 64) singletonRotary,
    by decide⟩

private theorem query_source :
    PackedHeadBlock.program 262144 query = ((Kernels.original.surfaceBody).drop 366).take 5 := by
  rfl

private theorem key_source :
    PackedHeadBlock.program 262144 key = ((Kernels.original.surfaceBody).drop 371).take 5 := by
  rfl

/-- Lane zero retains the non-rotary head value. All other lanes in the
observed head carry a BF16 zero, including either sign from the rotary half. -/
structure HeadOrigin (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : s.mem r 0 = bf (headLane side Bool.true)
  later : ∀ (i : Fin 256), i.val ≠ 0 → ∃ sign : Bool, s.mem r i.val = bf (FP.Value.zero .bf16 sign)

private theorem head_index (i stride h : Nat) (inside : i < 256) (fits : 256 ≤ stride) :
    (headOffset stride h).atLane i = i := by
  have row : i / 256 = 0 := Nat.div_eq_of_lt inside
  have head : i / 32768 = 0 := Nat.div_eq_of_lt (inside.trans (by decide))
  unfold headOffset component lowLane
  simp only [Offset.atLane, row, head, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    Nat.sub_zero, Nat.mod_eq_of_lt inside, Nat.div_eq_of_lt (inside.trans_le fits),
    Nat.mod_eq_of_lt (inside.trans_le fits)]

private theorem dot_origin (p : PackedHeadBlock.Layout) (s : State Word) (side : Bool) (stride : Nat)
    (outputHead : p.head = headOffset stride (if side then 256 else 448))
    (fits : 256 ≤ stride)
    (aligned : ∀ i < 192, s.mem (Region.cast p.headRegion) i = bf (headLane side (decide (i = 0))))
    (rotaryBounds : ∀ i < 256, p.rotary.atLane i < 64)
    (rotary : ZeroMemory s (Region.cast p.rotaryRegion) 64) :
    HeadOrigin (PackedHeadBlock.result 262144 p s) (Region.cast p.output) side := by
  have observed (i : Nat) (inside : i < 256) :=
    PackedHeadBlock.readback 262144 p s i (inside.trans (by decide))
  have readHead (i : Nat) (inside : i < 192) :
      (PackedHeadBlock.result 262144 p s).mem (Region.cast p.output) i =
        bf (headLane side (decide (i = 0))) := by
    rw [observed i (inside.trans (by decide))]
    simp only [PackedHeadBlock.atLane, Nat.mod_eq_of_lt (inside.trans (by decide : 192 < 256)), if_pos inside]
    rw [outputHead, head_index i _ _ (inside.trans (by decide)) fits, aligned i inside, read_bf]
    rfl
  constructor
  · exact readHead 0 (by decide)
  · intro i later
    by_cases inside : i.val < 192
    · refine ⟨Bool.false, ?_⟩
      rw [readHead i.val inside, decide_eq_false later]
      have zero : headLane side Bool.false = FP.Value.zero .bf16 Bool.false := by
        cases side <;> decide +kernel
      exact congrArg bf zero
    · obtain ⟨sign, zero⟩ := rotary _ (rotaryBounds i.val i.isLt)
      refine ⟨sign, ?_⟩
      rw [observed i.val i.isLt]
      simp only [PackedHeadBlock.atLane, Nat.mod_eq_of_lt i.isLt, if_neg inside]
      rw [zero, read_bf]
      rfl

attribute [local irreducible] PackedHeadBlock.result in
theorem execute (M : Algebra Word) (s : State Word)
    (q : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (k : MemoryAs s "vmm_3" 192 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))))
    (rotatedQ : ZeroMemory s "vcat_4" 64) (rotatedK : ZeroMemory s "vcat_5" 64) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 366 |>.take 10) s t ∧
      HeadOrigin t "vcat_6" Bool.true ∧ HeadOrigin t "vcat_7" Bool.false := by
  let a := PackedHeadBlock.result 262144 query s
  let t := PackedHeadBlock.result 262144 key a
  have qRead (i : Fin 262144) : query.head.atLane i.val < limits "vmm_1" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 262144 ≤ limits "vmm_1")
    simp only [query, headOffset, Offset.atLane]
    omega
  have kRead (i : Fin 262144) : key.head.atLane i.val < limits "vmm_3" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 458752 ≤ limits "vmm_3")
    simp only [key, headOffset, Offset.atLane]
    omega
  have qRot (i : Fin 262144) : query.rotary.atLane i.val < limits "vcat_4" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 65536 ≤ limits "vcat_4")
    simp only [query, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have kRot (i : Fin 262144) : key.rotary.atLane i.val < limits "vcat_5" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 8192 ≤ limits "vcat_5")
    simp only [key, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have qRan := pin
    (PackedHeadBlock.trace M 262144 query limits s qRead qRot (by decide +kernel)) query_source
  have kRan := pin
    (PackedHeadBlock.trace M 262144 key limits a kRead kRot (by decide +kernel)) key_source
  have queryOrigin : HeadOrigin a "vcat_6" Bool.true := by
    apply dot_origin query s Bool.true 2048 rfl (by decide) _ _ rotatedQ
    · intro i hi
      simpa only [query, Nat.mod_eq_of_lt (show i < 256 by omega)] using q i (by omega)
    · intro i hi
      simp only [query, singletonRotary, component, lowLane, Offset.atLane]
      omega
  have keyRotated : ZeroMemory a "vcat_5" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := rotatedK i hi
    exact ⟨sign, (PackedHeadBlock.frame 262144 query s "vcat_5" i (Or.inl (by decide))).trans word⟩
  have keyOrigin : HeadOrigin t "vcat_7" Bool.false := by
    apply dot_origin key a Bool.false 3584 rfl (by decide) _ _ keyRotated
    · intro i hi
      have saved := PackedHeadBlock.frame 262144 query s "vmm_3" i (Or.inl (by decide))
      exact saved.trans (by simpa only [Nat.mod_eq_of_lt (show i < 448 by omega)] using k i (by omega))
    · intro i hi
      simp only [key, singletonRotary, component, lowLane, Offset.atLane]
      omega
  have observed : HeadOrigin t "vcat_6" Bool.true := by
    refine ⟨(PackedHeadBlock.frame 262144 key a "vcat_6" 0 (Or.inl (by decide))).trans queryOrigin.first, ?_⟩
    intro i later
    obtain ⟨sign, word⟩ := queryOrigin.later i later
    exact ⟨sign, (PackedHeadBlock.frame 262144 key a "vcat_6" i.val (Or.inl (by decide))).trans word⟩
  have partition : ((Kernels.original.surfaceBody).drop 366).take 5 ++
      ((Kernels.original.surfaceBody).drop 371).take 5 =
      ((Kernels.original.surfaceBody).drop 366).take 10 := by rfl
  exact ⟨t, pin (qRan.concat kRan) partition, observed, keyOrigin⟩

#axiomsClean query_source
#axiomsClean key_source
#axiomsClean dot_origin
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceHeadConcat
