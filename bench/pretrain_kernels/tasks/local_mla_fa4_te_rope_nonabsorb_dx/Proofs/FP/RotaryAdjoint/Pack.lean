import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint.Stage672

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open RotaryMachine (machine)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

private def plan : Plan :=
  ⟨"r131_z", "r131_value",
    (.map .lane (.remainder .lane 192)), 128,
    ⟨"candidate_vadd_10"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 1024)) (.remainder .lane 256)) (.times .lane 1536)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 128)) (.remainder .lane 8)) (.times .lane 192))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.remainder .lane 128))),
    ⟨"candidate_vadd_15"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 1024)) (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 512))) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 192)) 128) (.remainder .lane 64)))⟩

private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev chunk := (local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody.drop 672).take 5

private theorem source : SelectionStage.code plan "candidate_vcat_5" 393216 = chunk := rfl

private theorem left_fit (i : Nat) : plan.leftIndex.offset i < 393216 := by
  change (((((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024) % 256) * 1536) + (((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128) % 8) * 192)) + (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) % 128)) < 393216
  have fit (a1 a2 a3 : Nat) : (((a1 % 256 * 1536) + (a2 % 8 * 192)) + a3 % 128) < 393216 := by omega
  exact fit ((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 1024)) ((((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)) / 128)) (((((((i / 196608) % 2) * 131072) + (((i / 192) % 128) * 1024)) + (((i / 24576) % 8) * 128)) + ((i % 192) - 0)))

private theorem right_fit (i : Nat) : plan.rightIndex.offset i < 131072 := by
  change ((((((i / 192) % 128) * 1024) + (((i / 196608) % 2) * 512)) + (((i / 24576) % 8) * 64)) + (((i % 192) - 128) % 64)) < 131072
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 128 * 1024) + (a2 % 2 * 512)) + (a3 % 8 * 64)) + a4 % 64) < 131072 := by omega
  exact fit ((i / 192)) ((i / 196608)) ((i / 24576)) (((i % 192) - 128))

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_10" 393216) (right : ZeroMemory s "candidate_vadd_15" 131072) :
    ∃ t, Trace (machine rest) caps chunk s t ∧ ZeroMemory t "candidate_vcat_5" 393216 := by
  obtain ⟨t, ran, cells⟩ := SelectionStage.execute (machine rest) caps plan "candidate_vcat_5" 393216 s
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
    rw [show Region.cast plan.leftSource = "candidate_vadd_10" from rfl, known, read_bf]
    rfl
  · rw [if_neg chosen] at cell
    obtain ⟨sign, known⟩ := right (plan.rightIndex.offset i) (right_fit i)
    refine ⟨sign, cell.trans ?_⟩
    rw [show Region.cast plan.rightSource = "candidate_vadd_15" from rfl, known, read_bf]
    rfl

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint.Stage672
