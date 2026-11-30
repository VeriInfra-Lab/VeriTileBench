import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateKeySaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp initialLatent sixteen32 inverse16 model witnessRest)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth model_key_width)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
private abbrev scratch := "candidate_"
private abbrev keyRest (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)
private abbrev machine (rest : Algebra Word) := model (witnessRest (withKeyWidth (keyRest rest)))

private theorem arithmetic_model (rest : Algebra Word) : machine rest = arithmetic rest := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums rest) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact normalization_backend (withKeyWidth rest)

private theorem source : ((KeyNormalizationStep29.code scratch "r27" 131072).surfaceBody ++
    (KeyNormalizationStep30.code scratch "r28" 131072).surfaceBody ++
    (KeyNormalizationStep31.code scratch "r29" 256).surfaceBody ++
    (KeyNormalizationStep32.code scratch "r30" 256).surfaceBody ++
    (KeyNormalizationStep33.code scratch "r31" 256).surfaceBody) = (body.drop 145).take 26 := rfl

attribute [local irreducible] Kernels.candidate KeyNormalizationStep29.evaluate
    KeyNormalizationStep30.evaluate KeyNormalizationStep31.evaluate
    KeyNormalizationStep32.evaluate KeyNormalizationStep33.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (arithmetic rest) bounds ((body.drop 145).take 26) s t ∧
      MemoryAs t "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32) ∧
      MemoryAs t "candidate_vrsqrt_1" 256 (fun _ => fp inverse16) := by
  let M := witnessRest (withKeyWidth (keyRest rest))
  let s0 := KeyNormalizationStep29.evaluate scratch "r27" M 131072 s
  have run0 : Trace (machine rest) bounds (KeyNormalizationStep29.code scratch "r27" 131072).surfaceBody s s0.val :=
    ⟨s0.property, KeyNormalizationStep29.safe scratch "r27" M 131072 s bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data0 := KeyNormalizationStep29.words scratch "r27" M 131072 s (Nat.le_refl _) latent
  let s1 := KeyNormalizationStep30.evaluate scratch "r28" M 131072 s0.val
  have run1 : Trace (machine rest) bounds (KeyNormalizationStep30.code scratch "r28" 131072).surfaceBody s0.val s1.val :=
    ⟨s1.property, KeyNormalizationStep30.safe scratch "r28" M 131072 s0.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data1 := KeyNormalizationStep30.words scratch "r28" M 131072 s0.val (Nat.le_refl _) data0
  let s2 := KeyNormalizationStep31.evaluate scratch "r29" M 256 s1.val
  have run2 : Trace (machine rest) bounds (KeyNormalizationStep31.code scratch "r29" 256).surfaceBody s1.val s2.val :=
    ⟨s2.property, KeyNormalizationStep31.safe scratch "r29" M 256 s1.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data2 := KeyNormalizationStep31.words scratch "r29" M 256 s1.val (Nat.le_refl _) (model_key_width (keyRest rest) _) data1
  let s3 := KeyNormalizationStep32.evaluate scratch "r30" M 256 s2.val
  have run3 : Trace (machine rest) bounds (KeyNormalizationStep32.code scratch "r30" 256).surfaceBody s2.val s3.val :=
    ⟨s3.property, KeyNormalizationStep32.safe scratch "r30" M 256 s2.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data3 := KeyNormalizationStep32.words scratch "r30" M 256 s2.val (Nat.le_refl _) data2
  let s4 := KeyNormalizationStep33.evaluate scratch "r31" M 256 s3.val
  have run4 : Trace (machine rest) bounds (KeyNormalizationStep33.code scratch "r31" 256).surfaceBody s3.val s4.val :=
    ⟨s4.property, KeyNormalizationStep33.safe scratch "r31" M 256 s3.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data4 := KeyNormalizationStep33.words scratch "r31" M 256 s3.val (Nat.le_refl _) data3

  have tail := run1.concat (run2.concat (run3.concat run4))
  have untouched : ((KeyNormalizationStep30.code scratch "r28" 131072).surfaceBody ++
      (KeyNormalizationStep31.code scratch "r29" 256).surfaceBody ++
      (KeyNormalizationStep32.code scratch "r30" 256).surfaceBody ++
      (KeyNormalizationStep33.code scratch "r31" 256).surfaceBody).all
      (avoids "candidate_vto_copy_18") = Bool.true := by decide +kernel
  have retained : MemoryAs s4.val "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32) :=
    fun i hi => (preserved (machine rest) "candidate_vto_copy_18" i _ untouched
      s0.val s4.val tail.ran).trans (data0 i hi)
  exact ⟨s4.val, arithmetic_model rest ▸ pin (run0.concat tail) source, retained, data4⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateKeySaved
