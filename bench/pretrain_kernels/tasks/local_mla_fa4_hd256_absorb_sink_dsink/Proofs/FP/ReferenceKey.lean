import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKeySource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens initialLatent witnessRest model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open NormalizationWords (withKeyWidth)
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsOriginal28)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceKeySource (names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000

private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev former := ProjectionPrelude.bounds
private abbrev limits := WitnessInput.bounds
private abbrev target := Kernels.original.surfaceBody
private abbrev arithmetic (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

abbrev TokenCells (s : State Word) := MemoryAs s "input0" 131072 (fun i => bf (tokens i))

abbrev KeyWeights (s : State Word) :=
  MemoryAs s "vto_copy_3" 294912 (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0))))

abbrev KeyGain (s : State Word) := MemoryAs s "vto_copy_4" 512 (fun _ => bf ScoreWitness.keyLatent)

abbrev Latent (s : State Word) :=
  MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))

private theorem layout :
    (donor.drop 146).take 8 ++ (donor.drop 154).take 41 = (donor.drop 146).take 49 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (tokenCells : TokenCells s) (weights : KeyWeights s) (gain : KeyGain s) :
    ∃ t, Trace (arithmetic rest) limits ((target.drop 156).take 49) s t ∧
      Latent t ∧ MemoryAs t "vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent) := by
  let seed := relabel names.symm s
  let primitive := witnessRest (withKeyWidth rest)
  have seedTokens : TokenCells seed := source_memory (names := names) (source := "input0") (by decide +kernel) tokenCells
  have seedWeights : KeyWeights seed :=
    source_memory (names := names) (source := "vto_copy_3") (by decide +kernel) weights
  have seedGain : KeyGain seed := source_memory (names := names) (source := "vto_copy_4") (by decide +kernel) gain
  obtain ⟨a, projection, frame, latent⟩ :=
    executeWordsOriginal28 primitive former seed seedTokens seedWeights
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gainAtProjection : KeyGain a := fun i live =>
    (frame "vto_copy_4" i (Or.inl (by decide))).trans (seedGain i live)
  obtain ⟨t, normalize, norm, writes⟩ := KeyNormalization.original rest a latent gainAtProjection
  have latentAtEnd : Latent t := ProjectionPrelude.keep writes (by decide +kernel) latent
  have ran := pin (projection.concat normalize) layout
  exact ⟨relabel names t, ReferenceKeySource.transport (arithmetic rest) s t ran,
    target_memory (names := names) (target := "vmm_2") (by decide +kernel) latentAtEnd,
    target_memory (names := names) (target := "vto_copy_22") (by decide +kernel) norm⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey
