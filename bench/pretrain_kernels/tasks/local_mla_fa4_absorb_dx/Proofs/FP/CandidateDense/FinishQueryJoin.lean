import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense.Stage806

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

private abbrev limits := WitnessBounds.bounds
private abbrev machine (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp.backend (withBf16Add (withBf16Negate rest))

private def plan : Plan :=
  ⟨"r159_z", "r159_value",
    (.map .lane (.remainder .lane 192)), 128,
    ⟨"candidate_vcat_7"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 1024)) (.remainder .lane 256)) (.times .lane 1536)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 128)) (.remainder .lane 8)) (.times .lane 192))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.remainder .lane 128))),
    ⟨"candidate_vadd_20"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 8192))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 192)) 128) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "candidate_vcat_11" 393216 = (Kernels.candidate.surfaceBody.drop 806).take 5 := rfl

private theorem left_fit (i : Nat) : plan.leftIndex.offset i < 393216 := by
  change (((((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024) % 256) * 1536) + (((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128) % 8) * 192)) + (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) % 128)) < 393216
  have fits (a1 a2 a3 : Nat) : (((a1 % 256 * 1536) + (a2 % 8 * 192)) + a3 % 128) < 393216 := by omega
  exact fits (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024) (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128) ((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0))

private theorem right_fit (i : Nat) : plan.rightIndex.offset i < 131072 := by
  change ((((((i / 196608) % 2) * 65536) + (((i / 24576) % 8) * 8192)) + (((i / 192) % 128) * 64)) + (((i % 192) - 128) % 64)) < 131072
  have fits (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 65536) + (a2 % 8 * 8192)) + (a3 % 128 * 64)) + a4 % 64) < 131072 := by omega
  exact fits (i / 196608) (i / 24576) (i / 192) ((i % 192) - 128)

attribute [local irreducible] Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vadd_20" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits ((Kernels.candidate.surfaceBody.drop 806).take 5) s t ∧
      MemoryAs t "candidate_vcat_11" 393216 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (machine rest) limits
    plan "candidate_vcat_11" 393216 s (by intro w; rfl) (by decide +kernel)
    (fun i => (left_fit i).trans_le (by decide +kernel))
    (fun i => (right_fit i).trans_le (by decide +kernel)) (by decide +kernel)
  refine ⟨t, pin ran exact_source, ?_⟩
  intro i hi
  refine (readback ⟨i,hi⟩).trans ?_
  simp only [Plan.words, Fin.val_mk]
  split
  · rw [show Region.cast plan.leftSource = "candidate_vcat_7" from rfl, first _ (left_fit i), read_bf]
    rfl
  · rw [show Region.cast plan.rightSource = "candidate_vadd_20" from rfl, second _ (right_fit i), read_bf]
    rfl

#axiomsClean execute_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense.Stage806
