import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceHeadConcat

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open ConcatIndex (Offset)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := BufferBounds.bounds

private def component (divisor count stride : Nat) : Offset :=
  .scale (.modulo (.divide .lane divisor) count) stride

private def lowLane : Offset := .modulo .lane 192

private def headOffset (rowStride headStride : Nat) : Offset :=
  let plane := Offset.combine
    (.combine (component 192 288 rowStride) (component 55296 8 headStride))
    (.subtract lowLane 0)
  .combine (.scale (.modulo (.divide plane rowStride) 288) rowStride)
    (.modulo plane rowStride)

private def singletonRotary : Offset :=
  .modulo (.subtract lowLane 128) 64

private def query : ConcatBlock.Layout :=
  ⟨"r73_z", "r73_value", ⟨"vmm_1"⟩, ⟨"vcat_5"⟩, ⟨"vcat_7"⟩, headOffset 1536 192,
    .combine (.combine (component 55296 8 18432) (component 192 288 64)) singletonRotary,
    by decide⟩

private def key : ConcatBlock.Layout :=
  ⟨"r74_z", "r74_value", ⟨"vmm_3"⟩, ⟨"vcat_6"⟩, ⟨"vcat_8"⟩, headOffset 2048 256,
    .combine (component 192 288 64) singletonRotary,
    by decide⟩

private theorem query_source :
    ConcatBlock.program 442368 query = ((Kernels.original.surfaceBody).drop 370).take 5 := by
  rfl

private theorem key_source :
    ConcatBlock.program 442368 key = ((Kernels.original.surfaceBody).drop 375).take 5 := by
  rfl

/-- The first retained output row of sequence three reads token 192.
Only the query row moves. The first key is row zero. -/
def offset (side : Bool) : Nat := if side then 36864 else 0

structure HeadOrigin (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : s.mem r (offset side) = bf (headLane side Bool.true)
  later : ∀ (j : Fin 192), j.val ≠ 0 → ∃ sign : Bool,
    s.mem r (offset side + j.val) = bf (FP.Value.zero .bf16 sign)

private theorem observe_head (p : ConcatBlock.Layout) (s : State Word) (side : Bool)
    (fits : offset side + 192 ≤ 442368) (rotarySize : Nat)
    (aligned : ∀ i < 128, s.mem (Region.cast p.headRegion) (p.head.atLane (offset side+i)) =
      bf (headLane side (decide (i=0))))
    (rotaryBounds : ∀ i < 192, p.rotary.atLane (offset side+i) < rotarySize)
    (rotary : ZeroMemory s (Region.cast p.rotaryRegion) rotarySize) :
    HeadOrigin (ConcatBlock.result 442368 p s) (Region.cast p.output) side := by
  have lane (i : Nat) (hi : i < 192) : (offset side + i) % 192 = i := by
    cases side
    · change (0 + i) % 192 = i
      omega
    · change (36864 + i) % 192 = i
      omega
  have read (i : Nat) (hi : i < 128) :
      (ConcatBlock.result 442368 p s).mem (Region.cast p.output) (offset side+i) =
        bf (headLane side (decide (i=0))) := by
    rw [ConcatBlock.readback _ _ _ _ (by omega)]
    simp only [ConcatBlock.atLane, lane i (by omega), if_pos hi, aligned i hi, read_bf]
    rfl
  constructor
  · simpa using read 0 (by decide)
  · intro i nz
    by_cases lo : i.val < 128
    · refine ⟨Bool.false, ?_⟩
      rw [read i.val lo, decide_eq_false nz]
      cases side <;> rfl
    · obtain ⟨sign, v⟩ := rotary _ (rotaryBounds i.val i.isLt)
      refine ⟨sign, ?_⟩
      rw [ConcatBlock.readback _ _ _ _ (by have k := i.isLt; omega)]
      simp only [ConcatBlock.atLane, lane _ i.isLt, if_neg lo, v, read_bf]
      rfl

attribute [local irreducible] ConcatBlock.result in
theorem execute (M : Algebra Word) (s : State Word)
    (q : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (k : MemoryAs s "vmm_3" 589824 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (rotatedQ : ZeroMemory s "vcat_5" 147456) (rotatedK : ZeroMemory s "vcat_6" 18432) :
    ∃ t, Trace (model M) limits ((Kernels.original.surfaceBody).drop 370 |>.take 10) s t ∧
      HeadOrigin t "vcat_7" Bool.true ∧ HeadOrigin t "vcat_8" Bool.false := by
  let a := ConcatBlock.result 442368 query s
  let t := ConcatBlock.result 442368 key a
  have qRead (i : Fin 442368) : query.head.atLane i.val < limits "vmm_1" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 442368 ≤ limits "vmm_1")
    simp only [query, headOffset, Offset.atLane]
    omega
  have kRead (i : Fin 442368) : key.head.atLane i.val < limits "vmm_3" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 589824 ≤ limits "vmm_3")
    simp only [key, headOffset, Offset.atLane]
    omega
  have qRot (i : Fin 442368) : query.rotary.atLane i.val < limits "vcat_5" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 147456 ≤ limits "vcat_5")
    simp only [query, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have kRot (i : Fin 442368) : key.rotary.atLane i.val < limits "vcat_6" := by
    apply Nat.lt_of_lt_of_le _ (by decide +kernel : 18432 ≤ limits "vcat_6")
    simp only [key, singletonRotary, lowLane, component, Offset.atLane]
    omega
  have qRan := local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources.pin
    (ConcatBlock.trace M 442368 query limits s qRead qRot (by decide +kernel)) (query_source)
  have kRan := local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources.pin
    (ConcatBlock.trace M 442368 key limits a kRead kRot (by decide +kernel)) (key_source)
  have queryOrigin : HeadOrigin a "vcat_7" Bool.true :=
    observe_head query s Bool.true (by decide) 147456 (by
      intro i li
      change s.mem "vmm_1" (query.head.atLane (36864 + i)) = _
      have chosen : (36864 + i) / 192 = 192 := by omega
      have lane : (36864 + i) % 192 = i := by omega
      have addr : query.head.atLane (36864+i) = 294912+i := by
        simp only [query, headOffset, component, lowLane, Offset.atLane]
        omega
      exact (by simpa [addr, show (294912+i)%192=i by omega] using q (294912+i) (by omega)))
      (by intro i hi; simp only [query, singletonRotary, component, lowLane, Offset.atLane, show offset Bool.false = 0 by rfl, show offset Bool.true = 36864 by rfl]; omega)
      rotatedQ
  have keyRotated : ZeroMemory a "vcat_6" 18432 := by
    intro i hi
    obtain ⟨sign, word⟩ := rotatedK i hi
    exact ⟨sign, (ConcatBlock.frame 442368 query s "vcat_6" i (Or.inl (by decide))).trans word⟩
  have keyOrigin : HeadOrigin t "vcat_8" Bool.false :=
    observe_head key a Bool.false (by decide) 18432 (by
      intro i hi
      have addr : key.head.atLane (offset Bool.false + i) = i := by
        simp only [key, headOffset, component, lowLane, Offset.atLane, show offset Bool.false = 0 by rfl, show offset Bool.true = 36864 by rfl]
        omega
      change a.mem "vmm_3" (key.head.atLane (offset Bool.false + i)) = _
      rw [addr]
      exact (ConcatBlock.frame 442368 query s "vmm_3" i (Or.inl (by decide))).trans
        (by simpa only [Nat.mod_eq_of_lt (show i < 256 by omega)] using k i (by omega)))
      (by intro i hi; simp only [key, singletonRotary, component, lowLane, Offset.atLane, show offset Bool.false = 0 by rfl, show offset Bool.true = 36864 by rfl]; omega)
      keyRotated
  have observed : HeadOrigin t "vcat_7" Bool.true := by
    refine ⟨(ConcatBlock.frame 442368 key a "vcat_7" (offset Bool.true) (Or.inl (by decide))).trans queryOrigin.first, ?_⟩
    intro i later
    obtain ⟨sign, word⟩ := queryOrigin.later i later
    exact ⟨sign, (ConcatBlock.frame 442368 key a "vcat_7" (offset Bool.true + i.val) (Or.inl (by decide))).trans word⟩
  have partition : ((Kernels.original.surfaceBody).drop 370).take 5 ++
      ((Kernels.original.surfaceBody).drop 375).take 5 =
      ((Kernels.original.surfaceBody).drop 370).take 10 := by rfl
  exact ⟨t, local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources.pin (qRan.concat kRan) partition, observed, keyOrigin⟩

#axiomsClean query_source
#axiomsClean key_source
#axiomsClean observe_head
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceHeadConcat
