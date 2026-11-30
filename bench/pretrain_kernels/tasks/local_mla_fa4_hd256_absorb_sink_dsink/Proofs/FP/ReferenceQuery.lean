import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.HeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQuery

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf sixteen16 one16 queryWord initialLatent headLane witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev former := ProjectionPrefix.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev block (i n : Nat) := (donor.drop i).take n
private abbrev Model := SinkPreparation.model
private abbrev names := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSource.names

abbrev TokenCells (s : State Word) := MemoryAs s "input0" 131072 (fun i => bf (tokens i))
abbrev QueryWeights (s : State Word) :=
  MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
abbrev QueryGain (s : State Word) := MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
abbrev QueryHeads (s : State Word) :=
  MemoryAs s "vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
abbrev Query (s : State Word) :=
  MemoryAs s "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M former code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem query_layout :
    block 99 8 ++ (block 107 36 ++ (block 143 5 ++ block 148 8)) = block 99 57 := rfl

attribute [local irreducible] QueryNormalization.Narrow.run in
private theorem query (rest : Algebra Word) (s : State Word) (data : TokenCells s) (queryWeights : QueryWeights s) (gain : QueryGain s) (heads : QueryHeads s) :
    ∃ t, Trace (Model rest) former (block 99 57) s t ∧ Query t := by
  let cfg := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest cfg
  have weights : MemoryAs s "vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i live
    simpa only [initialLatent, decide_eq_true_eq] using queryWeights i live
  obtain ⟨a, dot, _, product⟩ := QueryDot.execute QueryDot.originalLayout primitive former s data weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have queryDot : Trace (Model rest) former (block 99 8) s a :=
    pin dot QueryDot.original_source
  obtain ⟨b, normalized, words, _⟩ := NormalizedQuery.original_normalizes rest a product
    (keep queryDot (by decide +kernel) gain)
  let narrowLayout := QueryNormalization.Narrow.originalLayout
  let c := QueryNormalization.Narrow.run narrowLayout primitive 65536 b
  have narrowed : Trace (Model rest) former (block 143 5) b c.val :=
    pin ⟨c.property, QueryNormalization.Narrow.safe narrowLayout primitive 65536 b former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ QueryNormalization.Narrow.original_source
  have normalizedWords := QueryNormalization.Narrow.words narrowLayout primitive 65536 b (by decide) words
  obtain ⟨t, head, _, result⟩ := HeadDot.execute HeadDot.originalLayout cfg former c.val normalizedWords
    (keep narrowed (by decide +kernel)
      (keep normalized (by decide +kernel) (keep queryDot (by decide +kernel) heads)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ran : Trace (Model rest) former (block 148 8) c.val t := pin head HeadDot.original_source
  exact ⟨t, pin (queryDot.concat (normalized.concat (narrowed.concat ran))) query_layout, result⟩


private theorem correspondence_take {left right : List ComputeStmt} (count : Nat)
    (same : ProgramCorrespondence names left right) :
    ProgramCorrespondence names (left.take count) (right.take count) := by
  induction count generalizing left right with
  | zero => exact .empty
  | succ count ih =>
    cases same with
    | empty => exact .empty
    | cons first rest => exact .cons first (ih rest)

private theorem donor_query : ((donor.drop 99).take 208).take 57 = block 99 57 := rfl

private theorem target_query :
    ((local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.original.surfaceBody.drop 99).take 208).take 57 =
      (target.drop 99).take 57 := rfl

private theorem binding : ProgramCorrespondence names (block 99 57) ((target.drop 99).take 57) := by
  rw [← donor_query, ← target_query]
  exact correspondence_take 57 local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSource.middle_source

private def ports : List RegionName :=
  ["input0", "vadd_2", "vmean", "vmm", "vmm_1",
   "vmul_8", "vmul_9", "vpow_1", "vrsqrt", "vto_copy",
   "vto_copy_1", "vto_copy_18", "vto_copy_19", "vto_copy_2"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have matching : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem first_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block 99 27) := by
  prove_bound_transfer capacity

private theorem last_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block 126 30) := by
  prove_bound_transfer capacity

private theorem limits_layout : block 99 27 ++ block 126 30 = block 99 57 := rfl

private theorem transport_limits (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (block 99 57) :=
  limits_layout ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (first_limits M) (last_limits M)

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (tokens : TokenCells s) (weights : QueryWeights s) (gain : QueryGain s) (heads : QueryHeads s) :
    ∃ t, Trace (Model rest) limits ((target.drop 99).take 57) s t ∧ Query t := by
  let seed := relabel names.symm s
  have data : TokenCells seed := source_memory (names := names) (source := "input0") (by decide +kernel) tokens
  have seedWeights : QueryWeights seed :=
    source_memory (names := names) (source := "vto_copy") (by decide +kernel) weights
  have seedGain : QueryGain seed := source_memory (names := names) (source := "vto_copy_1") (by decide +kernel) gain
  have seedHeads : QueryHeads seed := source_memory (names := names) (source := "vto_copy_2") (by decide +kernel) heads
  obtain ⟨t, ran, word⟩ := query rest seed data seedWeights seedGain seedHeads
  have safe := trace (Model rest) former (sourceBounds names limits) _ (transport_limits _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (Model rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "vmm_1") (by decide +kernel) word⟩

#axiomsClean binding
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQuery
