import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original58SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf model witnessRest widthOriginal57 widthOriginal58 runOriginal57 runOriginal58
    safeOriginal57 safeOriginal58 stageWordsOriginal57 stageWordsOriginal58)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000

private abbrev limits := WitnessInput.bounds
private abbrev target := (Kernels.original.surfaceBody.drop 297).take 16

private def names : Renaming :=
  ⟨Equiv.refl _, Equiv.swap ("vto_copy_20" : RegionName) "vto_copy_21"⟩

private abbrev primitive (rest : Algebra Word) :=
  withBf16Sums (projectionRest (literalRest (withKeyWidth rest)))

private theorem model_eq (rest : Algebra Word) :
    model (witnessRest (primitive rest)) = arithmetic rest := rfl

private theorem source :
    ProgramCorrespondence names
      ((widthOriginal57 262144).surfaceBody ++ (widthOriginal58 262144).surfaceBody) target := by
  prove_reduction_correspondence

attribute [local irreducible] runOriginal57 in
private theorem widen (rest : Algebra Word) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (input : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)) :
    ∃ t, Trace (arithmetic rest) (sourceBounds names limits) (widthOriginal57 rows).surfaceBody s t ∧
      MemoryAs t "vto_copy_20" rows (fun _ => fp positiveInfinity) := by
  let M := witnessRest (primitive rest)
  let work := sourceBounds names limits
  let result := runOriginal57 M rows s
  have ran : Trace (model M) work (widthOriginal57 rows).surfaceBody s result.val :=
    ⟨result.property, safeOriginal57 M rows s work (by decide +kernel) rowsFit
      (rowsFit.trans (by decide +kernel))⟩
  exact ⟨result.val, model_eq rest ▸ ran, stageWordsOriginal57 M rows s rowsFit input⟩

attribute [local irreducible] runOriginal58 in
private theorem probabilities (rest : Algebra Word) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (input : MemoryAs s "vto_copy_20" 262144 (fun _ => fp positiveInfinity)) :
    ∃ t, Trace (arithmetic rest) (sourceBounds names limits) (widthOriginal58 rows).surfaceBody s t ∧
      MemoryAs t "vsoftmax" rows (fun _ => fp nan32) := by
  let M := witnessRest (primitive rest)
  let work := sourceBounds names limits
  let result := runOriginal58 M rows s
  have ran : Trace (model M) work (widthOriginal58 rows).surfaceBody s result.val :=
    ⟨result.property, safeOriginal58 M rows s work (by decide +kernel) rowsFit
      (rowsFit.trans (by decide +kernel))⟩
  exact ⟨result.val, model_eq rest ▸ ran, stageWordsOriginal58 (primitive rest) rows s rowsFit input⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)) :
    ∃ t, Trace (arithmetic rest) limits target s t ∧ MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let seed := relabel names.symm s
  obtain ⟨a, first, scores⟩ := widen rest 262144 (Nat.le_refl _) seed
    (source_memory (names := names) (source := "vadd_6") (by decide +kernel) input)
  obtain ⟨t, last, result⟩ := probabilities rest 262144 (Nat.le_refl _) a scores
  have ran := first.concat last
  exact ⟨relabel names t, source.transfer_trace (arithmetic rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := "vsoftmax") (by decide +kernel) result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceNormalization
