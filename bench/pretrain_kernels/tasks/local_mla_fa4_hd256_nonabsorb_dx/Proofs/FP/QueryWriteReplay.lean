import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.NormalizationReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryWriteReplay
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord one16 sixteen16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_hd256_absorb_dx
open Arithmetic (withBf16Add withBf16Negate)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 10500000

open local_mla_fa4_hd256_absorb_dx.CandidateMatrix
private abbrev body := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
theorem execute (rest : Algebra Word) (s : State Word)
    (key : s.mem "candidate_vmm_9" 0 = bf plus16)
    (query : MemoryAs s "candidate_vcat_11" 524288 (fun _ => bf plus16))
    (heads : MemoryAs s "candidate_vto_copy_2" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16)))
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16))
    (raw : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32))
    (inv : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16))
    (projection : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))) :
    ∃ t, Trace (GradientModel.candidate rest) caps ((body.drop 895).take 96) s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, first, gradient⟩ := QueryHead.execute rest s query heads
  obtain ⟨b, norm, normalized⟩ := NormalizationReplay.execute rest a
    (keep first (by decide +kernel) gain) (keep first (by decide +kernel) raw)
    (keep first (by decide +kernel) inv) gradient
  have headRun := first.concat norm
  obtain ⟨c, dot, right⟩ := InputFromQuery.execute rest b normalized
    (keep headRun (by decide +kernel) projection)
  have throughDot := headRun.concat dot
  have left := (preserved _ "candidate_vmm_9" 0 _ (by decide +kernel) _ _ throughDot.ran).trans key
  obtain ⟨t, store, out⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.candidate (withBf16Negate (GradientModel.withLiterals rest)) c left right
  have h : Trace (GradientModel.candidate rest) _ _ _ _ := Eq.mpr (congrArg (fun M => Trace M _ _ _ _) (BackendAgreement.gradient_model rest)) store
  exact ⟨t, pin (throughDot.concat h) (by rfl), out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryWriteReplay
