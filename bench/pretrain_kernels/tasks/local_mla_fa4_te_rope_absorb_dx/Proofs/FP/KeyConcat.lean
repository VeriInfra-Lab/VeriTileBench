import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyConcat

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

private def plan : Plan :=
  ⟨"r177_z", "r177_value",
    (.map .lane (.remainder .lane 576)), 512,
    ⟨"candidate_vto_copy_61"⟩, (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 512))) (.map (.sub (.map .lane (.remainder .lane 576)) 0) (.remainder .lane 512))),
    ⟨"candidate_vadd_16"⟩, (.add (.add (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 64)) (.remainder .lane 128)) (.times .lane 128)) (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 8192)) (.remainder .lane 2)) (.times .lane 64))) (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.remainder .lane 64)))⟩

private abbrev caps := WitnessInput.bounds
private abbrev chunk := (local_mla_fa4_te_rope_absorb_dx.Kernels.candidate.surfaceBody.drop 897).take 5

private theorem source : SelectionStage.code plan "candidate_vcat_12" 147456 = chunk := rfl

private theorem left_fit (i : Nat) : plan.leftIndex.offset i < 131072 := by
  change (((((i / 73728) % 2) * 65536) + (((i / 576) % 128) * 512)) + (((i % 576) - 0) % 512)) < 131072
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 65536) + (a2 % 128 * 512)) + a3 % 512) < 131072 := by omega
  exact fit ((i / 73728)) ((i / 576)) (((i % 576) - 0))

private theorem right_fit (i : Nat) : plan.rightIndex.offset i < 16384 := by
  change ((((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64) % 128) * 128) + ((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192) % 2) * 64)) + ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) % 64)) < 16384
  have fit (a1 a2 a3 : Nat) : (((a1 % 128 * 128) + (a2 % 2 * 64)) + a3 % 64) < 16384 := by omega
  exact fit (((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64)) (((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192)) ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)))

attribute [local irreducible] local_mla_fa4_te_rope_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vto_copy_61" 131072) (right : ZeroMemory s "candidate_vadd_16" 16384) :
    ∃ t, Trace (machine rest) caps chunk s t ∧ ZeroMemory t "candidate_vcat_12" 147456 := by
  obtain ⟨t, ran, cells⟩ := SelectionStage.execute (machine rest) caps plan "candidate_vcat_12" 147456 s
    (by intro w; rfl) (by decide +kernel)
    (fun i => (left_fit i).trans_le (by decide +kernel))
    (fun i => (right_fit i).trans_le (by decide +kernel)) (by decide +kernel)
  refine ⟨t, pin ran source, fun i live => ?_⟩
  have cell := cells ⟨i,live⟩
  simp only [Plan.words, Fin.val_mk] at cell
  by_cases chosen : plan.test.offset i < plan.threshold
  · rw [if_pos chosen] at cell
    obtain ⟨sign, known⟩ := left (plan.leftIndex.offset i) (left_fit i)
    refine ⟨sign, cell.trans ?_⟩
    rw [show Region.cast plan.leftSource = "candidate_vto_copy_61" from rfl, known, read_bf]
    rfl
  · rw [if_neg chosen] at cell
    obtain ⟨sign, known⟩ := right (plan.rightIndex.offset i) (right_fit i)
    refine ⟨sign, cell.trans ?_⟩
    rw [show Region.cast plan.rightSource = "candidate_vadd_16" from rfl, known, read_bf]
    rfl

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyConcat
