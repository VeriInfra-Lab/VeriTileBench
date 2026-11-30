import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint.Stage657

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

private abbrev limits := BufferBounds.bounds
private abbrev machine (rest : Algebra Word) :=
  local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine.machine rest

private def plan : Plan :=
  ⟨"r128_z", "r128_value",
    (.map .lane (.remainder .lane 192)), 128,
    ⟨"candidate_vadd_10"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 1024)) (.remainder .lane 256)) (.times .lane 1536)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 128)) (.remainder .lane 8)) (.times .lane 192))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.remainder .lane 128))),
    ⟨"candidate_vadd_17"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 8192))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 192)) 128) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "candidate_vcat_5" 393216 = (Kernels.candidate.surfaceBody.drop 657).take 5 := rfl

private theorem left_fit (i : Nat) : plan.leftIndex.offset i < 393216 := by
  change (((((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024) % 256) * 1536) + (((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128) % 8) * 192)) + (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) % 128)) < 393216
  have fits (a1 a2 a3 : Nat) : (((a1 % 256 * 1536) + (a2 % 8 * 192)) + a3 % 128) < 393216 := by omega
  exact fits (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024) (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128) ((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0))

private theorem right_fit (i : Nat) : plan.rightIndex.offset i < 131072 := by
  change ((((((i / 196608) % 2) * 65536) + (((i / 24576) % 8) * 8192)) + (((i / 192) % 128) * 64)) + (((i % 192) - 128) % 64)) < 131072
  have fits (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 65536) + (a2 % 8 * 8192)) + (a3 % 128 * 64)) + a4 % 64) < 131072 := by omega
  exact fits (i / 196608) (i / 24576) (i / 192) ((i % 192) - 128)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : ZeroMemory s "candidate_vadd_10" 393216)
    (second : ZeroMemory s "candidate_vadd_17" 131072) :
    ∃ t, Trace (machine rest) limits ((Kernels.candidate.surfaceBody.drop 657).take 5) s t ∧
      ZeroMemory t "candidate_vcat_5" 393216 := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (machine rest) limits
    plan "candidate_vcat_5" 393216 s (by intro w; rfl) (by decide +kernel)
    (fun i => (left_fit i).trans_le (by decide +kernel))
    (fun i => (right_fit i).trans_le (by decide +kernel)) (by decide +kernel)
  refine ⟨t, pin ran exact_source, ?_⟩
  intro i hi
  have data := readback ⟨i, hi⟩
  simp only [Plan.words, Fin.val_mk] at data
  split at data
  · obtain ⟨negative, known⟩ := first _ (left_fit i)
    rw [show Region.cast plan.leftSource = "candidate_vadd_10" from rfl, known, read_bf] at data
    exact ⟨negative, data⟩
  · obtain ⟨negative, known⟩ := second _ (right_fit i)
    rw [show Region.cast plan.rightSource = "candidate_vadd_17" from rfl, known, read_bf] at data
    exact ⟨negative, data⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint.Stage657
