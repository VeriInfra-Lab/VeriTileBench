import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferencePrefixSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.SinkAndMask
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.SinkPreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open ReferencePrefixSource (slice)

noncomputable section
set_option maxRecDepth 21500
set_option maxHeartbeats 10500000

private abbrev before := ReferencePrefixSource.donorBody
private abbrev body := ReferencePrefixSource.targetBody
private abbrev limits := WitnessInput.bounds
private abbrev castNames := ReferencePrefixSource.names
private abbrev seedNames := ReferenceAttentionSource.names

private theorem cut {M : Algebra Word} {b : RegionName → Nat} {left right : List ComputeStmt}
    {s t : State Word} (ran : Trace M b (left ++ right) s t) :
    ∃ a, Trace M b left s a ∧ Trace M b right a t := by
  have steps := ran.ran
  rw [run_append] at steps
  cases executed : run M left s with
  | none => simp [executed] at steps
  | some a =>
    rw [executed, Option.bind_some] at steps
    have safe := (Safety.traceSafeList_append M b left right s).mp ran.safe
    exact ⟨a, ⟨executed, safe.1⟩, ⟨steps, safe.2 a executed⟩⟩

private theorem keep {M : Algebra Word} {b : RegionName → Nat} {program : List ComputeStmt}
    {s t : State Word} {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (ran : Trace M b program s t) (frame : program.all (avoids r) = Bool.true)
    (data : MemoryAs s r n w) : MemoryAs t r n w :=
  fun i live => (preserved M r i program frame s t ran.ran).trans (data i live)

private theorem restore {M : Algebra Word} {b : RegionName → Nat} {program : List ComputeStmt}
    {s t : State Word} {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (ran : Trace M b program s t) (frame : program.all (avoids r) = Bool.true)
    (data : MemoryAs t r n w) : MemoryAs s r n w :=
  fun i live => (preserved M r i program frame s t ran.ran).symm.trans (data i live)

private theorem partition :
    slice before 0 80 ++ slice before 80 9 = before.take 89 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits (body.take 99) s t ∧
      local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.Ready (relabel seedNames.symm t) := by
  let M := arithmetic rest
  let source := relabel castNames.symm s
  have source_inputs : Inputs source :=
    ⟨source_memory (names := castNames) (source := "parameter0") (by decide +kernel) input.wq,
      source_memory (names := castNames) (source := "parameter1") (by decide +kernel) input.gq,
      source_memory (names := castNames) (source := "parameter2") (by decide +kernel) input.projQ,
      source_memory (names := castNames) (source := "parameter3") (by decide +kernel) input.wk,
      source_memory (names := castNames) (source := "parameter4") (by decide +kernel) input.gk,
      source_memory (names := castNames) (source := "parameter5") (by decide +kernel) input.projK,
      source_memory (names := castNames) (source := "parameter6") (by decide +kernel) input.wo,
      source_memory (names := castNames) (source := "input0") (by decide +kernel) input.tokens⟩
  obtain ⟨oldMask, oldSetup, ready⟩ := local_mla_fa4_hd256_absorb_dx.ReferencePreparation.execute rest source source_inputs
  obtain ⟨oldCast, casts, oldMaskRun⟩ := cut (partition.symm ▸ oldSetup)
  let a := relabel castNames oldCast
  have prepared := ReferencePrefixSource.Casts.transport M s oldCast casts
  have rawSink := keep prepared (by decide +kernel) sink
  let seed := relabel seedNames.symm a
  obtain ⟨tail, beforeMask, storedSink, storedMask⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSink.execute
    (withBf16Sums (withKeyWidth rest)) seed
    (source_memory (names := seedNames) (source := "parameter7") (by decide +kernel) rawSink)
  let t := relabel seedNames tail
  have newMask := ReferenceAttentionSource.SinkAndMask.transport M a tail beforeMask
  have throughPrefix := concatenate_prefix (body := body) (offset := 80) (count := 19) prepared newMask
  have undo : relabel seedNames.symm t = tail := by
    have involution : seedNames.symm.symm = seedNames := by
      generalize seedNames = ren
      cases ren
      simp only [Renaming.symm, Equiv.symm_symm]
    have inv := relabel_inverse seedNames.symm tail
    rwa [involution] at inv
  refine ⟨t, throughPrefix, ?_⟩
  rw [undo]
  have data0 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "input0") (target := "input0") (by decide +kernel)
      (target_memory (names := castNames) (source := "input0") (target := "input0") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.tokens)))
  have data1 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy") (target := "vto_copy") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy") (target := "vto_copy") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.queryWeight)))
  have data2 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_1") (target := "vto_copy_1") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_1") (target := "vto_copy_1") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.queryGain)))
  have data3 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_2") (target := "vto_copy_2") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_2") (target := "vto_copy_2") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.queryHeads)))
  have data4 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_3") (target := "vto_copy_3") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_3") (target := "vto_copy_3") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.keyWeight)))
  have data5 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_4") (target := "vto_copy_4") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_4") (target := "vto_copy_4") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.keyGain)))
  have data6 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vmul_5") (target := "vmul_5") (by decide +kernel)
      (target_memory (names := castNames) (source := "vmul_5") (target := "vmul_5") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.keyHeadsScaled)))
  have data7 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vmul_6") (target := "vmul_6") (by decide +kernel)
      (target_memory (names := castNames) (source := "vmul_6") (target := "vmul_6") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.prepared.outputWeightScaled)))
  have data8 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_18") (target := "vto_copy_5") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_5") (target := "vto_copy_5") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.keys)))
  have data9 := keep beforeMask (by decide +kernel)
    (source_memory (names := seedNames) (source := "vto_copy_6") (target := "vto_copy_6") (by decide +kernel)
      (target_memory (names := castNames) (source := "vto_copy_6") (target := "vto_copy_6") (by decide +kernel)
        (restore oldMaskRun (by decide +kernel) ready.output)))
  exact ⟨⟨data0, data1, data2, data3, data4, data5, data6, data7⟩,
    data8, data9, storedSink, storedMask⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.SinkPreparation
