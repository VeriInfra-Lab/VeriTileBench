import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadData
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateConcat

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ConcatIndex (Offset)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData (FirstHeads)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

private abbrev limits := BufferBounds.bounds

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

private theorem words (p : ConcatBlock.Layout) (s t : State Word) (side : Bool)
    (read : ∀ (g : Fin 8) (j : Fin 192), t.mem (Region.cast p.output) (g.val * 192 + j.val) =
      ConcatBlock.atLane p s (g.val * 192 + j.val))
    (plain : ∀ (g : Fin 8) (j : Fin 192), j.val < 128 →
      s.mem (Region.cast p.headRegion) (p.head.atLane (g.val * 192 + j.val)) =
        bf (headLane side (decide (j.val = 0))))
    (rope : ∀ (g : Fin 8) (j : Fin 192), 128 ≤ j.val →
      ∃ sign : Bool, s.mem (Region.cast p.rotaryRegion) (p.rotary.atLane (g.val * 192 + j.val)) =
        bf (FP.Value.zero .bf16 sign)) :
    FirstHeads t (Region.cast p.output) side := by
  have atLane (g : Fin 8) (j : Fin 192) (h : j.val < 128) :
      t.mem (Region.cast p.output) (g.val * 192 + j.val) =
        bf (headLane side (decide (j.val = 0))) := by
    rw [read g j]
    unfold ConcatBlock.atLane
    rw [show (g.val * 192 + j.val) % 192 = j.val by have hj := j.isLt; omega,
      if_pos h, plain g j h, read_bf] <;> rfl
  refine ⟨?_, ?_⟩
  · intro g
    have first := atLane g ⟨0, by decide⟩ (by decide)
    change t.mem (Region.cast p.output) (g.val * 192 + 0) = bf (headLane side Bool.true) at first
    rw [Nat.add_zero] at first
    exact first
  · intro g j later
    by_cases h : j.val < 128
    · refine ⟨Bool.false, ?_⟩
      rw [atLane g j h, decide_eq_false later]
      have zero : headLane side Bool.false = FP.Value.zero .bf16 Bool.false := by
        cases side <;> decide +kernel
      exact congrArg bf zero
    · obtain ⟨sign, zero⟩ := rope g j (by omega)
      refine ⟨sign, ?_⟩
      rw [read g j]
      unfold ConcatBlock.atLane
      rw [show (g.val * 192 + j.val) % 192 = j.val by have hj := j.isLt; omega,
        if_neg h, zero, read_bf] <;> rfl

#axiomsClean words

private theorem readback (p : ConcatBlock.Layout) (s : State Word) (g : Fin 8) (j : Fin 192) :
    (ConcatBlock.result 393216 p s).mem (Region.cast p.output) (g.val * 192 + j.val) =
      ConcatBlock.atLane p s (g.val * 192 + j.val) := by
  have gh := g.isLt
  have jh := j.isLt
  exact ConcatBlock.readback 393216 p s _ (by omega)

#axiomsClean readback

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

attribute [local irreducible] ConcatBlock.result in
private theorem q_words (s : State Word)
    (q : MemoryAs s "candidate_vmm_1" 1536 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rq : ZeroMemory s "candidate_vadd_4" 512) :
    FirstHeads (ConcatBlock.result 393216 qLayout s) "candidate_vcat_2" Bool.true := by
  apply words qLayout s _ Bool.true (readback qLayout s)
  · intro g j low
    have gFit := g.isLt
    have jFit := j.isLt
    have addr : qLayout.head.atLane (g.val * 192 + j.val) = g.val * 192 + j.val := by
      simp only [qLayout, queryHead, headCoordinate, part, lane, Offset.atLane]; omega
    rw [addr]
    simpa only [qLayout, show (g.val * 192 + j.val) % 192 = j.val by omega] using
      q (g.val * 192 + j.val) (by omega)
  · intro g j _
    have gh := g.isLt
    have jh := j.isLt
    exact rq _ (by simp only [qLayout, queryRotary, part, lane, Offset.atLane]; omega)

#axiomsClean q_words

private theorem query_frame (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vcat_2") :
    (ConcatBlock.result 393216 qLayout s).mem r i = s.mem r i :=
  ConcatBlock.frame 393216 qLayout s r i (Or.inl outside)

#axiomsClean query_frame

attribute [local irreducible] ConcatBlock.result in
private theorem key_words (s : State Word)
    (k : MemoryAs s "candidate_vbmm_2" 1024 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rk : ZeroMemory s "candidate_vadd_5" 64) :
    FirstHeads (ConcatBlock.result 393216 kLayout s) "candidate_vcat_3" Bool.false := by
  apply words kLayout s _ Bool.false (readback kLayout s)
  · intro g j low
    have gFit := g.isLt
    have jFit := j.isLt
    have addr : kLayout.head.atLane (g.val * 192 + j.val) = g.val * 128 + j.val := by
      simp only [kLayout, keyHead, headCoordinate, part, lane, Offset.atLane]
      omega
    rw [addr]
    simpa only [kLayout, show (g.val * 128 + j.val) % 128 = j.val by omega] using
      k (g.val * 128 + j.val) (by omega)
  · intro g j _
    have row : (g.val * 192 + j.val) / 1536 = 0 :=
      Nat.div_eq_of_lt (by have hg := g.isLt; have hj := j.isLt; omega)
    refine rk _ ?_
    simp only [kLayout, keyRotary, part, lane, Offset.atLane, row, Nat.zero_mod,
      Nat.zero_mul, Nat.zero_add]
    have within : (g.val * 192 + j.val) % 192 - 128 < 64 := by
      have h := j.isLt
      omega
    rw [Nat.div_eq_of_lt within, Nat.div_eq_of_lt (within.trans_le (by decide : 64 ≤ 8192))]
    simp only [Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_lt _ (by decide)

#axiomsClean key_words

attribute [local irreducible] ConcatBlock.result in
private theorem k_words (s : State Word)
    (k : MemoryAs s "candidate_vbmm_2" 1024 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rk : ZeroMemory s "candidate_vadd_5" 64) :
    FirstHeads (ConcatBlock.result 393216 kLayout (ConcatBlock.result 393216 qLayout s))
      "candidate_vcat_3" Bool.false := by
  apply key_words (ConcatBlock.result 393216 qLayout s)
  · intro i live
    exact (query_frame s "candidate_vbmm_2" i (by decide)).trans (k i live)
  · intro i live
    obtain ⟨sign, zero⟩ := rk i live
    exact ⟨sign, (query_frame s "candidate_vadd_5" i (by decide)).trans zero⟩

#axiomsClean k_words

private theorem joined_source :
    (SourceLayout.candidate.drop 309).take 5 ++
      (SourceLayout.candidate.drop 314).take 5 =
      (SourceLayout.candidate.drop 309).take 10 := by
  rfl

#axiomsClean joined_source

attribute [local irreducible] ConcatBlock.result Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word)
    (q : MemoryAs s "candidate_vmm_1" 1536 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (k : MemoryAs s "candidate_vbmm_2" 1024 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rq : ZeroMemory s "candidate_vadd_4" 512) (rk : ZeroMemory s "candidate_vadd_5" 64) :
    ∃ t, Trace (model M) limits (SourceLayout.candidate.drop 309 |>.take 10) s t ∧
      FirstHeads t "candidate_vcat_2" Bool.true ∧ FirstHeads t "candidate_vcat_3" Bool.false := by
  let a := ConcatBlock.result 393216 qLayout s
  let t := ConcatBlock.result 393216 kLayout a
  have qTrace := pin (ConcatBlock.trace M 393216 qLayout limits s q_fit q_rope_fit
    (by decide +kernel)) query_source
  have kTrace := pin (ConcatBlock.trace M 393216 kLayout limits a k_fit k_rope_fit
    (by decide +kernel)) key_source
  have qWords := q_words s q rq
  have kWords := k_words s k rk
  have merged := qTrace.concat kTrace
  refine ⟨t, pin merged joined_source, ⟨?_, ?_⟩, kWords⟩
  · intro g
    exact (ConcatBlock.frame 393216 kLayout a "candidate_vcat_2" _ (Or.inl (by decide))).trans (qWords.first g)
  · intro g j notFirst
    obtain ⟨sign, zero⟩ := qWords.later g j notFirst
    exact ⟨sign, (ConcatBlock.frame 393216 kLayout a "candidate_vcat_2" _ (Or.inl (by decide))).trans zero⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateConcat
