import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatBlock
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateHeadPacking

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ConcatIndex (Offset)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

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
  .combine (.combine (.combine (.scale (.modulo (.divide i 65536) 2) 65536)
    (.scale (.modulo (.divide i 64) 8) 8192))
    (.scale (.modulo (.divide i 512) 128) 64)) (.modulo i 64)

private def keyRotary : Offset :=
  let i := Offset.combine (part 1536 256 64) (.subtract lane 128)
  .combine (.combine (.scale (.modulo (.divide i 8192) 2) 8192)
    (.scale (.modulo (.divide i 64) 128) 64)) (.modulo i 64)

private def query : ConcatBlock.Layout :=
  ⟨"r54_z", "r54_value", ⟨"candidate_vmm_1"⟩, ⟨"candidate_vcat"⟩, ⟨"candidate_vcat_5"⟩,
    queryHead, queryRotary, by decide⟩

private def key : ConcatBlock.Layout :=
  ⟨"r55_z", "r55_value", ⟨"candidate_vbmm_4"⟩, ⟨"candidate_vcat_1"⟩, ⟨"candidate_vcat_6"⟩,
    keyHead, keyRotary, by decide⟩

private theorem query_source :
    ConcatBlock.program 393216 query = (SourceLayout.candidate.drop 282).take 5 := rfl

private theorem key_source :
    ConcatBlock.program 393216 key = (SourceLayout.candidate.drop 287).take 5 := rfl

private theorem partition :
    (SourceLayout.candidate.drop 282).take 5 ++ (SourceLayout.candidate.drop 287).take 5 =
      (SourceLayout.candidate.drop 282).take 10 := rfl

private theorem query_head_fit (i : Nat) : query.head.atLane i < 393216 := by
  simp only [query, queryHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem query_rotary_fit (i : Nat) : query.rotary.atLane i < 131072 := by
  simp only [query, queryRotary, part, lane, Offset.atLane]
  omega

private theorem key_head_fit (i : Nat) : key.head.atLane i < 262144 := by
  simp only [key, keyHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem key_rotary_fit (i : Nat) : key.rotary.atLane i < 16384 := by
  simp only [key, keyRotary, part, lane, Offset.atLane]
  omega

private theorem query_lane (i : Nat) (plain : i % 192 < 128) : query.head.atLane i % 192 = i % 192 := by
  simp only [query, queryHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem key_lane (i : Nat) (plain : i % 192 < 128) :
    key.head.atLane i % 128 = i % 192 := by
  simp only [key, keyHead, headCoordinate, part, lane, Offset.atLane]
  omega

private theorem at_lane (p : ConcatBlock.Layout) (s : State Word) (i : Nat) (side : Bool)
    (plain : i % 192 < 128 → s.mem (Region.cast p.headRegion) (p.head.atLane i) =
      bf (headLane side (decide (i % 192 = 0))))
    (rotary : s.mem (Region.cast p.rotaryRegion) (p.rotary.atLane i) = bf plus16) :
    ConcatBlock.atLane p s i = bf (headLane side (decide (i % 192 = 0))) := by
  unfold ConcatBlock.atLane
  by_cases live : i % 192 < 128
  · rw [if_pos live, plain live, read_bf]
    rfl
  · have nonzero : i % 192 ≠ 0 := by omega
    rw [if_neg live, rotary, read_bf, decide_eq_false nonzero]
    cases side <;> rfl

attribute [local irreducible] ConcatBlock.result in
set_option maxRecDepth 3000 in
private theorem packed_words (p : ConcatBlock.Layout) (s : State Word) (side : Bool)
    (plain : ∀ i, i % 192 < 128 → s.mem (Region.cast p.headRegion) (p.head.atLane i) =
      bf (headLane side (decide (i % 192 = 0))))
    (rotary : ∀ i, s.mem (Region.cast p.rotaryRegion) (p.rotary.atLane i) = bf plus16) :
    MemoryAs (ConcatBlock.result 393216 p s) (Region.cast p.output) 393216
      (fun i => bf (headLane side (decide (i % 192 = 0)))) := by
  intro i live
  exact (ConcatBlock.readback 393216 p s i live).trans (at_lane p s i side (plain i) (rotary i))

private theorem query_head_word (s : State Word)
    (head : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (i : Nat) (plain : i % 192 < 128) :
    s.mem (Region.cast query.headRegion) (query.head.atLane i) =
      bf (headLane Bool.true (decide (i % 192 = 0))) := by
  simpa only [query_lane i plain] using head (query.head.atLane i) (query_head_fit i)

private theorem key_head_word (s : State Word)
    (head : MemoryAs s "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (i : Nat) (plain : i % 192 < 128) :
    s.mem (Region.cast key.headRegion) (key.head.atLane i) =
      bf (headLane Bool.false (decide (i % 192 = 0))) := by
  simpa only [key_lane i plain] using head (key.head.atLane i) (key_head_fit i)

attribute [local irreducible] ConcatBlock.result in
set_option maxRecDepth 3000 in
private theorem query_words (s : State Word)
    (head : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    MemoryAs (ConcatBlock.result 393216 query s) "candidate_vcat_5" 393216
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
  packed_words query s Bool.true (query_head_word s head) (fun i => rotary _ (query_rotary_fit i))

attribute [local irreducible] ConcatBlock.result in
set_option maxRecDepth 3000 in
private theorem key_words (s : State Word)
    (head : MemoryAs s "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    MemoryAs (ConcatBlock.result 393216 key s) "candidate_vcat_6" 393216
      (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) :=
  packed_words key s Bool.false (key_head_word s head) (fun i => rotary _ (key_rotary_fit i))

#axiomsClean packed_words
#axiomsClean query_words
#axiomsClean key_words

private abbrev QueryWords (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

private abbrev KeyWords (s : State Word) :=
  MemoryAs s "candidate_vcat_6" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))

private theorem query_limits :
    393216 ≤ limits (Region.cast query.headRegion) ∧ 131072 ≤ limits (Region.cast query.rotaryRegion) ∧
      393216 ≤ limits (Region.cast query.output) := by
  decide +kernel

private theorem key_limits :
    262144 ≤ limits (Region.cast key.headRegion) ∧ 16384 ≤ limits (Region.cast key.rotaryRegion) ∧
      393216 ≤ limits (Region.cast key.output) := by
  decide +kernel

attribute [local irreducible] ConcatBlock.result Kernels.candidate in
private theorem query_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits ((SourceLayout.candidate.drop 282).take 5) s
      (ConcatBlock.result 393216 query s) :=
  pin (ConcatBlock.trace M 393216 query limits s
    (fun i => (query_head_fit i.val).trans_le query_limits.1)
    (fun i => (query_rotary_fit i.val).trans_le query_limits.2.1) query_limits.2.2) query_source

attribute [local irreducible] ConcatBlock.result Kernels.candidate in
private theorem key_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits ((SourceLayout.candidate.drop 287).take 5) s
      (ConcatBlock.result 393216 key s) :=
  pin (ConcatBlock.trace M 393216 key limits s
    (fun i => (key_head_fit i.val).trans_le key_limits.1)
    (fun i => (key_rotary_fit i.val).trans_le key_limits.2.1) key_limits.2.2) key_source

#axiomsClean query_trace
#axiomsClean key_trace

attribute [local irreducible] ConcatBlock.result Kernels.candidate in
private theorem run_query (M : Algebra Word) (s : State Word)
    (head : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 282).take 5) s t ∧ QueryWords t ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_5" → t.mem r i = s.mem r i :=
  ⟨ConcatBlock.result 393216 query s, query_trace M s, query_words s head rotary,
    fun r i outside => ConcatBlock.frame 393216 query s r i (Or.inl outside)⟩

attribute [local irreducible] ConcatBlock.result Kernels.candidate in
private theorem run_key (M : Algebra Word) (s : State Word)
    (head : MemoryAs s "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (rotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 287).take 5) s t ∧ KeyWords t ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_6" → t.mem r i = s.mem r i :=
  ⟨ConcatBlock.result 393216 key s, key_trace M s, key_words s head rotary,
    fun r i outside => ConcatBlock.frame 393216 key s r i (Or.inl outside)⟩

#axiomsClean run_query
#axiomsClean run_key

attribute [local irreducible] Kernels.candidate in
set_option maxRecDepth 4000 in
theorem execute (M : Algebra Word) (s : State Word)
    (queryInput : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keyInput : MemoryAs s "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (queryRotaryInput : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotaryInput : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 282).take 10) s t ∧
      QueryWords t ∧ KeyWords t := by
  obtain ⟨a, qTrace, queryCells, keeps⟩ := run_query M s queryInput queryRotaryInput
  have keySaved : MemoryAs a "candidate_vbmm_4" 262144
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) :=
    fun i live => (keeps "candidate_vbmm_4" i (by decide)).trans (keyInput i live)
  have rotarySaved : MemoryAs a "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    fun i live => (keeps "candidate_vcat_1" i (by decide)).trans (keyRotaryInput i live)
  obtain ⟨t, kTrace, keyCells, keepsQuery⟩ := run_key M a keySaved rotarySaved
  exact ⟨t, pin (qTrace.concat kTrace) partition,
    fun i live => (keepsQuery "candidate_vcat_5" i (by decide)).trans (queryCells i live), keyCells⟩

#axiomsClean query_source
#axiomsClean key_source
#axiomsClean query_lane
#axiomsClean key_lane
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateHeadPacking
