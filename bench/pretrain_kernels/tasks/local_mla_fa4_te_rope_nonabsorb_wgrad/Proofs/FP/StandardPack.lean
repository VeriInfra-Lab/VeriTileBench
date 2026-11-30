import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.WideScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadData
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack

open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ConcatIndex (Offset)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData (FirstHeads)

open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved avoids)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds

private def part (divisor modulus stride : Nat) : Offset :=
  .scale (.modulo (.divide .lane divisor) modulus) stride

private def lane : Offset := .modulo .lane 192

private def headCoordinate : Offset :=
  .combine (.combine (part 1536 256 1024) (part 192 8 128)) (.subtract lane 0)

private def queryHead : Offset :=
  let i := headCoordinate
  .combine (.combine (.combine (.scale (.modulo (.divide i 131072) 2) 196608)
    (.scale (.modulo (.divide i 1024) 128) 1536))
    (.scale (.modulo (.divide i 128) 8) 192)) (.modulo i 128)

private def keyHead : Offset :=
  let i := headCoordinate
  .combine (.combine (.scale (.modulo (.divide i 1024) 256) 1024)
    (.scale (.modulo (.divide i 128) 8) 128)) (.modulo i 128)

private def queryRotary : Offset :=
  let i := Offset.combine (.combine (part 1536 256 512) (part 192 8 64)) (.subtract lane 128)
  .combine (.combine (.combine (.scale (.modulo (.divide i 512) 128) 1024)
    (.scale (.modulo (.divide i 65536) 2) 512))
    (.scale (.modulo (.divide i 64) 8) 64)) (.modulo i 64)

private def keyRotary : Offset :=
  let i := Offset.combine (part 1536 256 64) (.subtract lane 128)
  .combine (.combine (.scale (.modulo (.divide i 64) 128) 128)
    (.scale (.modulo (.divide i 8192) 2) 64)) (.modulo i 64)

private def qLayout : ConcatBlock.Layout :=
  ⟨"r60_z", "r60_value", ⟨"candidate_vmm_1"⟩, ⟨"candidate_vadd_4"⟩, ⟨"candidate_vcat_2"⟩,
    queryHead, queryRotary, by decide⟩

private def kLayout : ConcatBlock.Layout :=
  ⟨"r61_z", "r61_value", ⟨"candidate_vbmm_2"⟩, ⟨"candidate_vadd_5"⟩, ⟨"candidate_vcat_3"⟩,
    keyHead, keyRotary, by decide⟩

private theorem query_source :
    ConcatBlock.program 393216 qLayout = (SourceLayout.candidate.drop 309).take 5 := by
  rfl

private theorem key_source :
    ConcatBlock.program 393216 kLayout = (SourceLayout.candidate.drop 314).take 5 := by
  rfl

#axiomsClean query_source
#axiomsClean key_source

private theorem q_fit (i : Fin 393216) :
    qLayout.head.atLane i.val < limits (Region.cast qLayout.headRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 393216 ≤ limits "candidate_vmm_1")
  simp only [qLayout, queryHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem q_rope_fit (i : Fin 393216) :
    qLayout.rotary.atLane i.val < limits (Region.cast qLayout.rotaryRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 131072 ≤ limits "candidate_vadd_4")
  simp only [qLayout, queryRotary, part, lane, Offset.atLane]
  omega

private theorem k_fit (i : Fin 393216) :
    kLayout.head.atLane i.val < limits (Region.cast kLayout.headRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 262144 ≤ limits "candidate_vbmm_2")
  simp only [kLayout, keyHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem k_rope_fit (i : Fin 393216) :
    kLayout.rotary.atLane i.val < limits (Region.cast kLayout.rotaryRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 16384 ≤ limits "candidate_vadd_5")
  simp only [kLayout, keyRotary, part, lane, Offset.atLane]
  omega

#axiomsClean q_fit
#axiomsClean q_rope_fit
#axiomsClean k_fit
#axiomsClean k_rope_fit


/-- The distinguished head lane is fixed. Other lanes retain their IEEE zero sign. -/
def Head16 (s : State Word) (p : RegionName) (n : Nat) (side : Bool) : Prop :=
  ∀ i < n, if i % 192 = 0 then s.mem p i = bf (headLane side Bool.true)
      else ∃ sign, s.mem p i = bf (FP.Value.zero .bf16 sign)

def Head32 (s : State Word) (p : RegionName) (n : Nat) (side : Bool) : Prop :=
  ∀ i < n, if i % 192 = 0 then s.mem p i = fp (headWord side)
      else ∃ sign, s.mem p i = fp (FP.Value.zero .fp32 sign)

theorem keep16 {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    {port : RegionName} {n : Nat} {side : Bool}
    (ran : Trace M b code s t) (unchanged : code.all (avoids port) = Bool.true)
    (data : Head16 s port n side) : Head16 t port n side := by
  intro i hi
  rw [preserved M _ i code unchanged s t ran.ran]
  exact data i hi

theorem keep32 {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {code : List ComputeStmt}
    {port : RegionName} {n : Nat} {side : Bool}
    (ran : Trace M b code s t) (unchanged : code.all (avoids port) = Bool.true)
    (data : Head32 s port n side) : Head32 t port n side := by
  intro i hi
  rw [preserved M _ i code unchanged s t ran.ran]
  exact data i hi

theorem read32 {s : State Word} {port : RegionName} {n : Nat} {side : Bool}
    (data : Head32 s port n side) {i : Nat} (inside : i < n) {lane : Nat}
    (index : i % 192 = lane) :
    if lane = 0 then ((s.mem port i).read .real).f32 = headWord side
    else IsZero ((s.mem port i).read .real).f32 := by
  have this := data i inside
  rw [index] at this
  by_cases h : lane = 0
  · rw [if_pos h] at this ⊢
    rw [this, read_fp]
    rfl
  · rw [if_neg h] at this ⊢
    obtain ⟨sign, read⟩ := this
    rw [read, read_fp]
    exact ⟨sign, rfl⟩

private theorem join_words (p : ConcatBlock.Layout) (s : State Word) (side : Bool)
    (head : ∀ i < 393216, i % 192 < 128 →
      s.mem (Region.cast p.headRegion) (p.head.atLane i) = bf (headLane side (decide (i % 192 = 0))))
    (rope : ∀ i < 393216, 128 ≤ i % 192 →
      ∃ sign, s.mem (Region.cast p.rotaryRegion) (p.rotary.atLane i) = bf (FP.Value.zero .bf16 sign)) :
    Head16 (ConcatBlock.result 393216 p s) (Region.cast p.output) 393216 side := by
  intro i live
  rw [ConcatBlock.readback _ _ _ _ live]
  unfold ConcatBlock.atLane
  by_cases h : i % 192 = 0
  · rw [if_pos h, if_pos (by omega), head i live (by omega), decide_eq_true h, read_bf]
    rfl
  · rw [if_neg h]
    by_cases r : i % 192 < 128
    · rw [if_pos r, head i live r, decide_eq_false h, read_bf]
      exact ⟨Bool.false, by cases side <;> rfl⟩
    · obtain ⟨sign, value⟩ := rope i live (by omega)
      rw [if_neg r, value, read_bf]
      exact ⟨sign, rfl⟩

private theorem q_word (s : State Word)
    (head : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rot : ZeroMemory s "candidate_vadd_4" 131072) :
    Head16 (ConcatBlock.result 393216 qLayout s) "candidate_vcat_2" 393216 Bool.true := by
  apply join_words qLayout s
  · intro i live low
    have address : qLayout.head.atLane i % 192 = i % 192 := by
      simp only [qLayout, queryHead, headCoordinate, part, lane, Offset.atLane]
      omega
    rw [← address]
    exact head _ (by simp only [qLayout, queryHead, headCoordinate, part, lane, Offset.atLane]; omega)
  · intro i live _
    exact rot _ (by simp only [qLayout, queryRotary, part, lane, Offset.atLane]; omega)

private theorem k_word (s : State Word)
    (head : MemoryAs s "candidate_vbmm_2" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rot : ZeroMemory s "candidate_vadd_5" 16384) :
    Head16 (ConcatBlock.result 393216 kLayout s) "candidate_vcat_3" 393216 Bool.false := by
  apply join_words kLayout s
  · intro i live low
    have address : kLayout.head.atLane i % 128 = i % 192 := by
      simp only [kLayout, keyHead, headCoordinate, part, lane, Offset.atLane]
      omega
    rw [← address]
    exact head _ (by simp only [kLayout, keyHead, headCoordinate, part, lane, Offset.atLane]; omega)
  · intro i live _
    exact rot _ (by simp only [kLayout, keyRotary, part, lane, Offset.atLane]; omega)

private theorem joined_source :
    (SourceLayout.candidate.drop 309).take 5 ++ (SourceLayout.candidate.drop 314).take 5 =
    (SourceLayout.candidate.drop 309).take 10 := rfl

attribute [local irreducible] ConcatBlock.result in
theorem concat (M : Algebra Word) (s : State Word)
    (q : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (k : MemoryAs s "candidate_vbmm_2" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rq : ZeroMemory s "candidate_vadd_4" 131072) (rk : ZeroMemory s "candidate_vadd_5" 16384) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 309).take 10) s t ∧
      Head16 t "candidate_vcat_2" 393216 Bool.true ∧ Head16 t "candidate_vcat_3" 393216 Bool.false := by
  let a := ConcatBlock.result 393216 qLayout s
  let t := ConcatBlock.result 393216 kLayout a
  have qTrace := pin (ConcatBlock.trace M 393216 qLayout limits s q_fit q_rope_fit
    (by decide +kernel)) query_source
  have kTrace := pin (ConcatBlock.trace M 393216 kLayout limits a k_fit k_rope_fit
    (by decide +kernel)) key_source
  have key := k_word a (keep qTrace (by decide +kernel) k) (zero_keep qTrace (by decide +kernel) rk)
  exact ⟨t, pin (qTrace.concat kTrace) joined_source,
    keep16 kTrace (by decide +kernel) (q_word s q rq), key⟩

#axiomsClean read32
#axiomsClean concat

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack
