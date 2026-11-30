import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryHeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.PackedHeadBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.PackedWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ConcatIndex (Offset)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := ProjectionPrefix.bounds

private def part (divisor modulus stride : Nat) : Offset :=
  .scale (.modulo (.divide .lane divisor) modulus) stride

/-- Each head has one active channel. The remaining words may have either zero sign. -/
def ScoreWords (s : State Word) (r : RegionName) (side : Bool) : Prop :=
  ∀ i, i < 262144 → ∃ v : FP.Value .bf16, s.mem r i = bf v ∧
    if i % 256 = 0 then v = headLane side Bool.true else ∃ sign : Bool, v = FP.Value.zero .bf16 sign

private def lane : Offset := .modulo .lane 256

private def head (rowStride headStride : Nat) : Offset :=
  let coord := Offset.combine (.combine (part 2048 128 1536) (part 256 8 192)) (.subtract lane 0)
  .combine (.combine (.scale (.modulo (.divide coord 1536) 128) rowStride)
    (.scale (.modulo (.divide coord 192) 8) headStride)) (.modulo coord 192)


private def qRope : Offset :=
  let coord := Offset.combine (.combine (part 2048 128 512) (part 256 8 64)) (.subtract lane 192)
  .combine (.combine (.scale (.modulo (.divide coord 64) 8) 8192)
    (.scale (.modulo (.divide coord 512) 128) 64)) (.modulo coord 64)

private def kRope : Offset :=
  let coord := Offset.combine (part 2048 128 64) (.subtract lane 192)
  .combine (.scale (.modulo (.divide coord 64) 128) 64) (.modulo coord 64)

private def qLayout : PackedHeadBlock.Layout :=
  ⟨"r64_z", "r64_value", ⟨"candidate_vmm_1"⟩, ⟨"candidate_vcat_4"⟩, ⟨"candidate_vcat_6"⟩,
    head 2048 256, qRope, by decide⟩

private def kLayout : PackedHeadBlock.Layout :=
  ⟨"r65_z", "r65_value", ⟨"candidate_vbmm"⟩, ⟨"candidate_vcat_5"⟩, ⟨"candidate_vcat_7"⟩,
    head 1536 192, kRope, by decide⟩

private theorem query_source :
    PackedHeadBlock.program 262144 qLayout = (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop 328).take 5 := rfl

private theorem key_source :
    PackedHeadBlock.program 262144 kLayout = (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop 333).take 5 := rfl

#axiomsClean query_source
#axiomsClean key_source

private theorem q_fit (i : Fin 262144) :
    qLayout.head.atLane i.val < limits (Region.cast qLayout.headRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 262144 ≤ limits "candidate_vmm_1")
  simp only [qLayout, head, part, lane, Offset.atLane]
  omega

private theorem q_rope_fit (i : Fin 262144) :
    qLayout.rotary.atLane i.val < limits (Region.cast qLayout.rotaryRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 65536 ≤ limits "candidate_vcat_4")
  simp only [qLayout, qRope, part, lane, Offset.atLane]
  omega

private theorem k_fit (i : Fin 262144) :
    kLayout.head.atLane i.val < limits (Region.cast kLayout.headRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 196608 ≤ limits "candidate_vbmm")
  simp only [kLayout, head, part, lane, Offset.atLane]
  omega

private theorem k_rope_fit (i : Fin 262144) :
    kLayout.rotary.atLane i.val < limits (Region.cast kLayout.rotaryRegion) := by
  apply Nat.lt_of_lt_of_le _ (by decide +kernel : 8192 ≤ limits "candidate_vcat_5")
  simp only [kLayout, kRope, part, lane, Offset.atLane]
  omega

#axiomsClean q_fit
#axiomsClean q_rope_fit
#axiomsClean k_fit
#axiomsClean k_rope_fit


private theorem words (p : PackedHeadBlock.Layout) (s : State Word) (side : Bool) (stride count rotatedCount : Nat)
    (raw : MemoryAs s (Region.cast p.headRegion) count (fun a => bf (headLane side (decide (a % stride = 0)))))
    (rotated : ZeroMemory s (Region.cast p.rotaryRegion) rotatedCount)
    (plainAt : ∀ i < 262144, i % 256 < 192 → p.head.atLane i < count ∧ p.head.atLane i % stride = i % 256)
    (ropeAt : ∀ i < 262144, ¬ i % 256 < 192 → p.rotary.atLane i < rotatedCount) :
    ScoreWords (PackedHeadBlock.result 262144 p s) (Region.cast p.output) side := by
  intro i hi
  rw [PackedHeadBlock.readback _ _ _ _ hi]
  unfold PackedHeadBlock.atLane
  by_cases low : i % 256 < 192
  · obtain ⟨fit, lane⟩ := plainAt i hi low
    rw [if_pos low, raw _ fit, read_bf, lane]
    refine ⟨_, rfl, ?_⟩
    by_cases origin : i % 256 = 0
    · rw [if_pos origin, decide_eq_true origin]
    · rw [if_neg origin, decide_eq_false origin]
      cases side <;> exact ⟨Bool.false, by decide +kernel⟩
  · obtain ⟨sign, zero⟩ := rotated _ (ropeAt i hi low)
    rw [if_neg low, zero, read_bf]
    refine ⟨_, rfl, ?_⟩
    rw [if_neg (by omega : i % 256 ≠ 0)]
    exact ⟨sign, rfl⟩

theorem keepWords {s t : State Word} {r : RegionName} {side : Bool} {M : Algebra Word}
    {b : RegionName → Nat} {code : List ComputeStmt} (trace : Trace M b code s t)
    (free : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r) = Bool.true)
    (data : ScoreWords s r side) : ScoreWords t r side := by
  intro i fit
  obtain ⟨v, old, active⟩ := data i fit
  exact ⟨v, (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved _ _ _ _ free _ _ trace.ran).trans old, active⟩

theorem execute (M : Algebra Word) (s : State Word)
    (q : MemoryAs s "candidate_vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (k : MemoryAs s "candidate_vbmm" 196608 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))))
    (rq : ZeroMemory s "candidate_vcat_4" 65536) (rk : ZeroMemory s "candidate_vcat_5" 8192) :
    ∃ t, Trace (model M) limits ((local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop 328).take 10) s t ∧
      ScoreWords t "candidate_vcat_6" Bool.true ∧ ScoreWords t "candidate_vcat_7" Bool.false := by
  let a := PackedHeadBlock.result 262144 qLayout s
  let t := PackedHeadBlock.result 262144 kLayout a
  have first := pin (PackedHeadBlock.trace M 262144 qLayout limits s q_fit q_rope_fit (by decide +kernel)) query_source
  have last := pin (PackedHeadBlock.trace M 262144 kLayout limits a k_fit k_rope_fit (by decide +kernel)) key_source
  have left := words qLayout s Bool.true 256 262144 65536 q rq
    (by intro i hi low; simp only [qLayout, head, part, lane, Offset.atLane]; constructor <;> omega)
    (by intro i hi low; simp only [qLayout, qRope, part, lane, Offset.atLane]; omega)
  have right := words kLayout a Bool.false 192 196608 8192
    (keep first (by decide +kernel) k) (zero_keep first (by decide +kernel) rk)
    (by intro i hi low; simp only [kLayout, head, part, lane, Offset.atLane]; constructor <;> omega)
    (by intro i hi low; simp only [kLayout, kRope, part, lane, Offset.atLane]; omega)
  exact ⟨t, pin (first.concat last) (by rfl), keepWords last (by decide +kernel) left, right⟩
#axiomsClean keepWords
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.PackedWords
