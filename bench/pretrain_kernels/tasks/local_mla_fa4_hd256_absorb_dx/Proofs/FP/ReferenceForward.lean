import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceScoreDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Heads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.RotaryQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.RotaryKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFrontSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open ReferenceFrontSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000
attribute [local irreducible] Transfers

private abbrev oldNames := local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.names

private theorem layout (code : List ComputeStmt) :
    slice code 89 57 ++ (slice code 146 49 ++ (slice code 195 8 ++
      (slice code 203 35 ++ (slice code 238 35 ++ slice code 273 24)))) = slice code 89 208 := by
  unfold slice
  rw [← List.drop_drop (i := 35) (j := 238), ← List.take_add]
  rw [← List.drop_drop (i := 35) (j := 203), ← List.take_add]
  rw [← List.drop_drop (i := 8) (j := 195), ← List.take_add]
  rw [← List.drop_drop (i := 49) (j := 146), ← List.take_add]
  rw [← List.drop_drop (i := 57) (j := 89), ← List.take_add]

private theorem source : ProgramCorrespondence names (slice donorBody 89 208) (slice targetBody 89 208) :=
  layout donorBody ▸ layout targetBody ▸
    join Query.correspondence (join Key.correspondence (join Heads.correspondence
      (join RotaryQuery.correspondence (join RotaryKey.correspondence Scores.correspondence))))

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donorBody 89 208) :=
  layout donorBody ▸ append (Query.bounded M) (append (Key.bounded M) (append (Heads.bounded M)
    (append (RotaryQuery.bounded M) (append (RotaryKey.bounded M) (Scores.bounded M)))))

private theorem pull {s : State Word} {old middle target : RegionName} {n : Nat} {word : Nat → Cell Word}
    (first : oldNames.regions old = middle) (second : names.regions middle = target)
    (seen : MemoryAs s target n word) : MemoryAs (relabel oldNames.symm (relabel names.symm s)) old n word :=
  source_memory (names := oldNames) first (source_memory (names := names) second seen)

private theorem donor_input (s : State Word) (ready : ReferencePreparation.Ready s) :
    ReferenceScoreDonor.Inputs (relabel oldNames.symm (relabel names.symm s)) :=
  ⟨⟨pull (middle := "input0") (by decide +kernel) (by decide +kernel) ready.prepared.tokens,
      pull (middle := "vto_copy") (by decide +kernel) (by decide +kernel) ready.prepared.queryWeight,
      pull (middle := "vto_copy_1") (by decide +kernel) (by decide +kernel) ready.prepared.queryGain,
      pull (middle := "vto_copy_2") (by decide +kernel) (by decide +kernel) ready.prepared.queryHeads,
      pull (middle := "vto_copy_3") (by decide +kernel) (by decide +kernel) ready.prepared.keyWeight,
      pull (middle := "vto_copy_4") (by decide +kernel) (by decide +kernel) ready.prepared.keyGain,
      pull (middle := "vmul_5") (by decide +kernel) (by decide +kernel) ready.prepared.keyHeadsScaled,
      pull (middle := "vmul_6") (by decide +kernel) (by decide +kernel) ready.prepared.outputWeightScaled⟩,
    pull (middle := "vto_copy_16") (by decide +kernel) (by decide +kernel) ready.keys,
    pull (middle := "vmasked_fill") (by decide +kernel) (by decide +kernel) ready.mask⟩

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 297) s t ∧
      MemoryAs t "vadd_6" 262144 (fun _ => bf positiveInf16) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun _ => bf plus16) := by
  obtain ⟨a, start, ready⟩ := ReferencePreparation.execute rest s input
  let before := relabel names.symm a
  obtain ⟨t, numerical, scores⟩ :=
    ReferenceScoreDonor.execute rest (relabel oldNames.symm before) (donor_input a ready)
  let middle := relabel oldNames t
  have previous := local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.transport_scores
    (arithmetic rest) before t numerical
  have ran := transfer (arithmetic rest) _ _ a middle source (bounded (arithmetic rest)) previous
  have observed : MemoryAs (relabel names middle) "vadd_6" 262144 (fun _ => bf positiveInf16) :=
    target_memory (names := names) (source := "vadd_6") (by decide +kernel)
      (target_memory (names := oldNames) (target := "vadd_6") (by decide +kernel) scores)
  have output : MemoryAs (relabel names middle) "vto_copy_6" 1048576 (fun _ => bf plus16) :=
    fun i fit => (preserved (arithmetic rest) "vto_copy_6" i _ (by decide +kernel) a _ ran.ran).trans
      (ready.output i fit)
  exact ⟨relabel names middle,
    concatenate_prefix (limits := limits) (body := targetBody) (offset := 89) (count := 208) start ran,
    observed, output⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceForward
