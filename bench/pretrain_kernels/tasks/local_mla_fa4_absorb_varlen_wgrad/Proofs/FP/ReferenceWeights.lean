import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceWeights

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp tokens queryWord one16 sixteen16 projectionScale)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev source := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody Bool.false
private abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (source.drop offset).take count

abbrev RawKey (s : State Word) :=
  MemoryAs s "vmul_5" 1048576 (fun i => fp (FP.mul .ieeeValue
    (local_mla_fa4_absorb_fwd.WitnessInput.keyHeads i) projectionScale))

abbrev RawOutput (s : State Word) := MemoryAs s "vmul_6" 524288 (fun _ => fp zero32)

structure Prepared (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "vto_copy_3" 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "vto_copy_4" 512 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
  rawKey : RawKey s
  rawOutput : RawOutput s

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vmul", "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5", "vmul_6", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4"]

private theorem cap (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have h : ports.all (fun r => decide (former r = limits r)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r used)

private theorem cap0 (M : Algebra Word) : Transfers M former limits (slice 0 25) := by
  prove_bound_transfer cap

private theorem cap1 (M : Algebra Word) : Transfers M former limits (slice 25 25) := by
  prove_bound_transfer cap

private theorem cap2 (M : Algebra Word) : Transfers M former limits (slice 50 20) := by
  prove_bound_transfer cap

private theorem bounds_layout :
    slice 0 25 ++ (slice 25 25 ++ slice 50 20) = source.take 70 := rfl

private theorem sameSource : body.take 70 = source.take 70 := rfl

private theorem weights_layout : source.take 80 = source.take 70 ++ slice 70 10 := rfl

private theorem scale_layout :
    source.take 70 = source.take 35 ++ (slice 35 5 ++ (slice 40 5 ++ slice 45 25)) := rfl

private theorem keyCode :
    (local_mla_fa4_absorb_fwd.ProjectionStep07.code "" 1048576).surfaceBody = slice 35 5 := rfl

private theorem outputCode :
    (VeriTile.Triton.FP.NonAbsorbWideScore.widthOriginal8 524288).surfaceBody = slice 40 5 := rfl

private theorem unchangedEarlier {M : Algebra Word} {s t : State Word} {r : RegionName}
    {length : Nat} {v : Nat → Cell Word} (walk : Trace M former (slice 70 10) s t)
    (fixed : (slice 70 10).all (avoids r) = Bool.true) (data : MemoryAs t r length v) :
    MemoryAs s r length v :=
  fun i live => (preserved M r i _ fixed s t walk.ran).symm.trans (data i live)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 70) s t ∧ Prepared t := by
  let M := backend rest
  let atom := primitive rest
  obtain ⟨u, all, data⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionRun.original Bool.false
    (withSincos rest) s input
  obtain ⟨t, firstStages, finalCasts⟩ := split (pin all weights_layout)
  obtain ⟨a, early, restOfPrefix⟩ := split (pin firstStages scale_layout)
  obtain ⟨b, scaledKey, projectionTail⟩ := split restOfPrefix
  obtain ⟨c, scaledOutput, packed⟩ := split projectionTail
  let key := local_mla_fa4_absorb_fwd.ProjectionStep07.evaluate "" atom 1048576 a
  have keyEqual : key.val = b := Option.some.inj
    (key.property.symm.trans (pin scaledKey keyCode.symm).ran)
  have keyWord : RawKey b := keyEqual ▸ local_mla_fa4_absorb_fwd.ProjectionStep07.words "" atom
    1048576 a (Nat.le_refl _) (keep early (by decide +kernel) input.projK)
  let output := VeriTile.Triton.FP.NonAbsorbWideScore.runOriginal8 atom 524288 b
  have outputEqual : output.val = c := Option.some.inj
    (output.property.symm.trans (pin scaledOutput outputCode.symm).ran)
  have outputWord : RawOutput c := outputEqual ▸
    VeriTile.Triton.FP.NonAbsorbWideScore.stageWordsOriginal8 atom 524288 b (Nat.le_refl _)
      (keep (early.concat scaledKey) (by decide +kernel) input.wo)
  have bounds : Transfers M former limits (source.take 70) :=
    bounds_layout ▸ append (cap0 M) (append (cap1 M) (cap2 M))
  have checked : Trace M limits (body.take 70) s t := by
    rw [sameSource]
    exact ⟨firstStages.ran, trace M former limits _ bounds s firstStages.safe⟩
  exact ⟨t, checked, ⟨unchangedEarlier finalCasts (by decide +kernel) data.tokens,
    unchangedEarlier finalCasts (by decide +kernel) data.queryWeight,
    unchangedEarlier finalCasts (by decide +kernel) data.queryGain,
    unchangedEarlier finalCasts (by decide +kernel) data.queryHeads,
    unchangedEarlier finalCasts (by decide +kernel) data.keyWeight,
    unchangedEarlier finalCasts (by decide +kernel) data.keyGain,
    keep (scaledOutput.concat packed) (by decide +kernel) keyWord,
    keep packed (by decide +kernel) outputWord⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceWeights
