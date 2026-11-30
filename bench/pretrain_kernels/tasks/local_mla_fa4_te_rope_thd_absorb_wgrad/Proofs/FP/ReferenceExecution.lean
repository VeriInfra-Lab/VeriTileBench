import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceInputsSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferencePositionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferencePositionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferencePositionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceKeySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceLogitsSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceLogitsSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceOutputSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.ReferenceLogitTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeightCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceFinal

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (nan32)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (backend)
open TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_varlen_wgrad

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 25000000

private abbrev shifted := Bool.false
private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev stage (offset count : Nat) := (body.drop offset).take count

private theorem weight_layout :
    ReferenceInputsSource.donor.take 70 ++ (ReferenceInputsSource.donor.drop 70).take 5 =
      ReferenceInputsSource.slice ReferenceInputsSource.donor 0 75 := rfl

private theorem log_layout :
    ReferenceLogitsSource.slice ReferenceLogitsSource.donor 195 114 ++
      ReferenceLogitsSource.slice ReferenceLogitsSource.donor 309 115 =
      ReferenceLogitsSource.slice ReferenceLogitsSource.donor 195 229 := rfl

private theorem whole_layout :
    stage 0 75 ++ (stage 75 47 ++ (stage 122 30 ++ (stage 152 38 ++ (stage 190 5 ++
      (stage 195 114 ++ (stage 309 115 ++ stage 424 62)))))) = body := rfl

private theorem source_inputs {s : State Word} (input : Inputs s) :
    Inputs (relabel ReferenceInputsSource.names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  let wNames := ReferenceInputsSource.names
  let pNames := ReferencePositionSource.names
  let kNames := ReferenceKeySource.names
  let n := ReferenceLogitsSource.names
  let oNames := ReferenceOutputSource.names
  obtain ⟨w, before, packed⟩ := ReferenceWeights.execute rest (relabel wNames.symm s) (source_inputs input)
  obtain ⟨a, cast, output⟩ := ReferenceWeightCasts.output rest w packed.rawOutput
  let a' := relabel wNames a
  have first := ReferenceInputsSource.Slice.execute M s a (pin (before.concat cast) weight_layout)
  obtain ⟨b, angles, words⟩ := ReferenceAnglesRun.execute rest shifted (relabel pNames.symm a')
  obtain ⟨c, trig, cos, sin⟩ := ReferenceTrigonometry.execute rest shifted b words
  obtain ⟨d, maskCode, mask⟩ := ReferenceMaskRun.execute rest shifted c
  let d' := relabel pNames d
  have position := ReferencePositionSource.Part1.execute M a' b angles
  have trigRun := ReferencePositionSource.Part2.execute M (relabel pNames b) c ((relabel_inverse pNames.symm b).symm ▸ trig)
  have maskRun := ReferencePositionSource.Part3.execute M (relabel pNames c) d ((relabel_inverse pNames.symm c).symm ▸ maskCode)
  have middle := position.concat (trigRun.concat maskRun)
  obtain ⟨e, keyCode, key⟩ := ReferenceWeightCasts.key rest (relabel kNames.symm d')
    (source_memory (names := kNames) rfl
      (keep middle (by decide +kernel) (target_memory (names := wNames) rfl
        (keep cast (by decide +kernel) packed.rawKey))))
  let e' := relabel kNames e
  have keyRun := ReferenceKeySource.Slice.execute M d' e keyCode
  have retain := middle.concat keyRun
  let seed := relabel n.symm e'
  have prepared : Prepared "" seed := ⟨
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.tokens))),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.queryWeight))),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.queryGain))),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.queryHeads))),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.keyWeight))),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl (keep cast (by decide +kernel) packed.keyGain))),
    source_memory (names := n) rfl (target_memory (names := kNames) rfl key),
    source_memory (names := n) rfl (keep retain (by decide +kernel) (target_memory (names := wNames) rfl output))⟩
  obtain ⟨f, logits, nan⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceLogitTrace.execute rest shifted seed divisor prepared
    (fun i hi => source_memory (names := n) (source := "vto_copy_17") rfl
      (keep (maskRun.concat keyRun) (by decide +kernel) (target_memory (names := pNames) rfl cos)) i (by omega))
    (fun i hi => source_memory (names := n) (source := "vto_copy_18") rfl
      (keep (maskRun.concat keyRun) (by decide +kernel) (target_memory (names := pNames) rfl sin)) i (by omega))
    (source_memory (names := n) rfl (keep keyRun (by decide +kernel) (target_memory (names := pNames) rfl mask)))
  obtain ⟨g, log1, log2⟩ := split (pin logits log_layout.symm)
  let f' := relabel n f
  have logRun1 := ReferenceLogitsSource.Part1.execute M e' g log1
  have logRun2 := ReferenceLogitsSource.Part2.execute M (relabel n g) f ((relabel_inverse n.symm g).symm ▸ log2)
  have data : (relabel oNames.symm f').mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem oNames.symm f' "vsoftmax" 0).trans ((relabel_mem n f "vsoftmax" 0).trans nan)
  obtain ⟨t, tail, out⟩ := ReferenceFinal.execute rest (relabel oNames.symm f') data
  have finish := ReferenceOutputSource.Slice.execute M f' t tail
  exact ⟨relabel oNames t, pin (first.concat (position.concat (trigRun.concat (maskRun.concat
    (keyRun.concat (logRun1.concat (logRun2.concat finish))))))) whole_layout,
    (relabel_mem oNames t "out" 0).trans out⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceExecution
