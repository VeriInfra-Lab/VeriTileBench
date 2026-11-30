import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.PackKeyGradient

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_dx

open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

private def plan : Plan :=
  ⟨"r143_z", "r143_value",
    (.map .lane (.remainder .lane 320)), 256,
    ⟨"candidate_vto_copy_33"⟩, (.add (.add (.map (.map (.map .lane (.quotient .lane 40960)) (.remainder .lane 2)) (.times .lane 32768)) (.map (.map (.map .lane (.quotient .lane 320)) (.remainder .lane 128)) (.times .lane 256))) (.map (.sub (.map .lane (.remainder .lane 320)) 0) (.remainder .lane 256))),
    ⟨"candidate_vadd_16"⟩, (.add (.add (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 40960)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 320)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 320)) 256)) (.quotient .lane 8192)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 40960)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 320)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 320)) 256)) (.quotient .lane 64)) (.remainder .lane 128)) (.times .lane 64))) (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 40960)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 320)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 320)) 256)) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "candidate_vcat_6" 81920 = (Kernels.candidate.surfaceBody.drop 733).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((i / 40960) % 2) * 32768) + (((i / 320) % 128) * 256)) + (((i % 320) - 0) % 256)) < WitnessInput.bounds "candidate_vto_copy_33"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 32768) + (a2 % 128 * 256)) + a3 % 256) < 65536 := by omega
  exact (fit (i / 40960) (i / 320) ((i % 320) - 0)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change ((((((((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256)) / 8192) % 2) * 8192) + ((((((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256)) / 64) % 128) * 64)) + ((((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256)) % 64)) < WitnessInput.bounds "candidate_vadd_16"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 8192) + (a2 % 128 * 64)) + a3 % 64) < 16384 := by omega
  exact (fit ((((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256)) / 8192) ((((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256)) / 64) (((((i / 40960) % 2) * 8192) + (((i / 320) % 128) * 64)) + ((i % 320) - 256))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vto_copy_33" 65536 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vadd_16" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (GradientModel.candidate rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 733).take 5) s t ∧
      MemoryAs t "candidate_vcat_6" 81920 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (GradientModel.candidate rest) WitnessInput.bounds
    plan "candidate_vcat_6" 81920 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, ?_⟩
  intro i hi
  refine (readback ⟨i,hi⟩).trans ?_
  simp only [Plan.words, Fin.val_mk]
  split
  · rw [show Region.cast plan.leftSource = "candidate_vto_copy_33" from rfl,
      first _ (left_fit i), read_bf]
    rfl
  · rw [show Region.cast plan.rightSource = "candidate_vadd_16" from rfl,
      second _ (right_fit i), read_bf]
    rfl

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.PackKeyGradient
