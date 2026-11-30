import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceHeadConcat

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open ConcatIndex (Offset)
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := BufferBounds.bounds

private def component (divisor count stride : Nat) : Offset :=
  .scale (.modulo (.divide .lane divisor) count) stride

private def lowLane : Offset := .modulo .lane 192

private def headOffset (rowStride headStride : Nat) : Offset :=
  let plane := Offset.combine
    (.combine (component 192 128 rowStride) (component 24576 8 headStride))
    (.subtract lowLane 0)
  .combine (.scale (.modulo (.divide plane rowStride) 128) rowStride)
    (.modulo plane rowStride)

private def singletonRotary : Offset :=
  .modulo (.subtract lowLane 128) 64

private def query : ConcatBlock.Layout :=
  ⟨"r75_z", "r75_value", ⟨"vmm_1"⟩, ⟨"vcat_5"⟩, ⟨"vcat_7"⟩, headOffset 1536 192,
    .combine (.combine (component 24576 8 8192) (component 192 128 64)) singletonRotary,
    by decide⟩

private def key : ConcatBlock.Layout :=
  ⟨"r76_z", "r76_value", ⟨"vmm_3"⟩, ⟨"vcat_6"⟩, ⟨"vcat_8"⟩, headOffset 2048 256,
    .combine (component 192 128 64) singletonRotary,
    by decide⟩

private theorem query_source (shifted : Bool) :
    ConcatBlock.program 196608 query = ((SourceLayout.referenceBody shifted).drop 379).take 5 := by
  cases shifted <;> rfl

private theorem key_source (shifted : Bool) :
    ConcatBlock.program 196608 key = ((SourceLayout.referenceBody shifted).drop 384).take 5 := by
  cases shifted <;> rfl

/-- Lane zero retains the non-rotary head value. All other lanes in the
observed head carry a BF16 zero, including either sign from the rotary half. -/
structure HeadOrigin (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : s.mem r 0 = bf (headLane side Bool.true)
  later : ∀ (i : Fin 192), i.val ≠ 0 → ∃ sign : Bool, s.mem r i.val = bf (FP.Value.zero .bf16 sign)

private theorem head_index (i stride h : Nat) (inside : i < 192) (fits : 192 ≤ stride) :
    (headOffset stride h).atLane i = i := by
  have row : i / 192 = 0 := Nat.div_eq_of_lt inside
  have head : i / 24576 = 0 := Nat.div_eq_of_lt (inside.trans (by decide))
  unfold headOffset component lowLane
  simp only [Offset.atLane, row, head, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    Nat.sub_zero, Nat.mod_eq_of_lt inside, Nat.div_eq_of_lt (inside.trans_le fits),
    Nat.mod_eq_of_lt (inside.trans_le fits)]

private theorem dot_origin (p : ConcatBlock.Layout) (s : State Word) (side : Bool) (stride : Nat)
    (outputHead : p.head = headOffset stride (if side then 192 else 256))
    (fits : 192 ≤ stride)
    (aligned : ∀ i < 128, s.mem (Region.cast p.headRegion) i = bf (headLane side (decide (i = 0))))
    (rotaryBounds : ∀ i < 192, p.rotary.atLane i < 64)
    (rotary : ZeroMemory s (Region.cast p.rotaryRegion) 64) :
    HeadOrigin (ConcatBlock.result 196608 p s) (Region.cast p.output) side := by
  have observed (i : Nat) (inside : i < 192) :=
    ConcatBlock.readback 196608 p s i (inside.trans (by decide))
  have readHead (i : Nat) (inside : i < 128) :
      (ConcatBlock.result 196608 p s).mem (Region.cast p.output) i =
        bf (headLane side (decide (i = 0))) := by
    rw [observed i (inside.trans (by decide))]
    simp only [ConcatBlock.atLane, Nat.mod_eq_of_lt (inside.trans (by decide : 128 < 192)), if_pos inside]
    rw [outputHead, head_index i _ _ (inside.trans (by decide)) fits, aligned i inside, read_bf]
    rfl
  constructor
  · exact readHead 0 (by decide)
  · intro i later
    by_cases inside : i.val < 128
    · refine ⟨Bool.false, ?_⟩
      rw [readHead i.val inside, decide_eq_false later]
      have zero : headLane side Bool.false = FP.Value.zero .bf16 Bool.false := by
        cases side <;> decide +kernel
      exact congrArg bf zero
    · obtain ⟨sign, zero⟩ := rotary _ (rotaryBounds i.val i.isLt)
      refine ⟨sign, ?_⟩
      rw [observed i.val i.isLt]
      simp only [ConcatBlock.atLane, Nat.mod_eq_of_lt i.isLt, if_neg inside]
      rw [zero, read_bf]
      rfl

attribute [local irreducible] ConcatBlock.result in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (q : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (k : MemoryAs s "vmm_3" 192 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (rotatedQ : ZeroMemory s "vcat_5" 64) (rotatedK : ZeroMemory s "vcat_6" 64) :
    ∃ t, Trace (model M) limits ((SourceLayout.referenceBody shifted).drop 379 |>.take 10) s t ∧
      HeadOrigin t "vcat_7" Bool.true ∧ HeadOrigin t "vcat_8" Bool.false := by
  let a := ConcatBlock.result 196608 query s
  let t := ConcatBlock.result 196608 key a
  have qRead (i : Fin 196608) : query.head.atLane i.val < limits "vmm_1" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 196608 ≤ limits "vmm_1")
    simp only [query, headOffset, Offset.atLane]
    omega
  have kRead (i : Fin 196608) : key.head.atLane i.val < limits "vmm_3" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 262144 ≤ limits "vmm_3")
    simp only [key, headOffset, Offset.atLane]
    omega
  have qRot (i : Fin 196608) : query.rotary.atLane i.val < limits "vcat_5" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 65536 ≤ limits "vcat_5")
    simp only [query, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have kRot (i : Fin 196608) : key.rotary.atLane i.val < limits "vcat_6" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 8192 ≤ limits "vcat_6")
    simp only [key, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have qRan := TraceSources.pin
    (ConcatBlock.trace M 196608 query limits s qRead qRot (by decide +kernel)) (query_source shifted)
  have kRan := TraceSources.pin
    (ConcatBlock.trace M 196608 key limits a kRead kRot (by decide +kernel)) (key_source shifted)
  have queryOrigin : HeadOrigin a "vcat_7" Bool.true := by
    apply dot_origin query s Bool.true 1536 rfl (by decide) _ _ rotatedQ
    · intro i hi
      simpa only [query, Nat.mod_eq_of_lt (show i < 192 by omega)] using q i (by omega)
    · intro i hi
      simp only [query, singletonRotary, component, lowLane, Offset.atLane]
      omega
  have keyRotated : ZeroMemory a "vcat_6" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := rotatedK i hi
    exact ⟨sign, (ConcatBlock.frame 196608 query s "vcat_6" i (Or.inl (by decide))).trans word⟩
  have keyOrigin : HeadOrigin t "vcat_8" Bool.false := by
    apply dot_origin key a Bool.false 2048 rfl (by decide) _ _ keyRotated
    · intro i hi
      have saved := ConcatBlock.frame 196608 query s "vmm_3" i (Or.inl (by decide))
      exact saved.trans (by simpa only [Nat.mod_eq_of_lt (show i < 256 by omega)] using k i (by omega))
    · intro i hi
      simp only [key, singletonRotary, component, lowLane, Offset.atLane]
      omega
  have observed : HeadOrigin t "vcat_7" Bool.true := by
    refine ⟨(ConcatBlock.frame 196608 key a "vcat_7" 0 (Or.inl (by decide))).trans queryOrigin.first, ?_⟩
    intro i later
    obtain ⟨sign, word⟩ := queryOrigin.later i later
    exact ⟨sign, (ConcatBlock.frame 196608 key a "vcat_7" i.val (Or.inl (by decide))).trans word⟩
  have partition : ((SourceLayout.referenceBody shifted).drop 379).take 5 ++
      ((SourceLayout.referenceBody shifted).drop 384).take 5 =
      ((SourceLayout.referenceBody shifted).drop 379).take 10 := by cases shifted <;> rfl
  exact ⟨t, TraceSources.pin (qRan.concat kRan) partition, observed, keyOrigin⟩

#axiomsClean query_source
#axiomsClean key_source
#axiomsClean dot_origin
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceHeadConcat
