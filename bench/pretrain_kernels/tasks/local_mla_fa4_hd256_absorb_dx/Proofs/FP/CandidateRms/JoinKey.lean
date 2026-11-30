import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage882

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

private def plan : Plan :=
  ⟨"r174_z", "r174_value",
    (.map .lane (.remainder .lane 576)), 512,
    ⟨"candidate_vto_copy_53"⟩, (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 512))) (.map (.sub (.map .lane (.remainder .lane 576)) 0) (.remainder .lane 512))),
    ⟨"candidate_vadd_19"⟩, (.add (.add (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 8192)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 64)) (.remainder .lane 128)) (.times .lane 64))) (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "candidate_vcat_12" 147456 = (Kernels.candidate.surfaceBody.drop 882).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((i / 73728) % 2) * 65536) + (((i / 576) % 128) * 512)) + (((i % 576) - 0) % 512)) < WitnessInput.bounds "candidate_vto_copy_53"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 65536) + (a2 % 128 * 512)) + a3 % 512) < 131072 := by omega
  exact (fit (i / 73728) (i / 576) ((i % 576) - 0)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change ((((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192) % 2) * 8192) + ((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64) % 128) * 64)) + ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) % 64)) < WitnessInput.bounds "candidate_vadd_19"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 8192) + (a2 % 128 * 64)) + a3 % 64) < 16384 := by omega
  exact (fit ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192) ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64) (((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vto_copy_53" 131072 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vadd_19" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (GradientModel.candidate rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 882).take 5) s t ∧
      MemoryAs t "candidate_vcat_12" 147456 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (GradientModel.candidate rest) WitnessInput.bounds
    plan "candidate_vcat_12" 147456 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, ?_⟩
  intro i hi
  refine (readback ⟨i,hi⟩).trans ?_
  simp only [Plan.words, Fin.val_mk]
  split
  · rw [show Region.cast plan.leftSource = "candidate_vto_copy_53" from rfl,
      first _ (left_fit i), read_bf]
    rfl
  · rw [show Region.cast plan.rightSource = "candidate_vadd_19" from rfl,
      second _ (right_fit i), read_bf]
    rfl

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage882
