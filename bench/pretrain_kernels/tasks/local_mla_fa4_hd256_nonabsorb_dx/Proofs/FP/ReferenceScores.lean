import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.OriginalForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.ReferenceScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32 positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private abbrev donor := local_mla_fa4_hd256_nonabsorb_fwd.Kernels.original.surfaceBody

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (OriginalForward.backend rest) WitnessInput.bounds (Kernels.original.surfaceBody.take 313)
      (job.initial WitnessInput.sample) t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let s := job.initial WitnessInput.sample
  let b := FP.HD256NonAbsorbScore.bounds
  have fit : Fits b := witness_fits
  obtain ⟨s0,t0,input_input0,input_vadd,input_vadd_1,input_vmul_2,input_vmul_3,input_vmul_5,input_vmul_6,input_vto_copy⟩ := original_chunk0 rest b fit s (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl) (by intro i _; rw [Invocation.initial_mem]; rfl)
  obtain ⟨s1,t1,input_input0,input_vmasked_fill,input_vto_copy,input_vto_copy_1,input_vto_copy_2,input_vto_copy_3,input_vto_copy_4,input_vto_copy_5,input_vto_copy_6⟩ := original_chunk1 rest b fit s0 input_input0 input_vadd input_vadd_1 input_vmul_2 input_vmul_3 input_vmul_5 input_vmul_6 input_vto_copy
  obtain ⟨s2,t2,input_input0,input_vmasked_fill,input_vmm_1,input_vto_copy_3,input_vto_copy_4,input_vto_copy_5,input_vto_copy_6⟩ := original_chunk2 rest b fit s1 input_input0 input_vmasked_fill input_vto_copy input_vto_copy_1 input_vto_copy_2 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s3,t3,input_vmasked_fill,input_vmm_1,input_vmm_2,input_vmm_3,input_vto_copy_6⟩ := original_chunk3 rest b fit s2 input_input0 input_vmasked_fill input_vmm_1 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s4,t4,input_vcat,input_vcat_1,input_vmasked_fill,input_vmm_1,input_vmm_3,input_vto_copy_6⟩ := original_chunk4 rest b fit s3 input_vmasked_fill input_vmm_1 input_vmm_2 input_vmm_3 input_vto_copy_6
  obtain ⟨s5,t5,input_vmm_3,input_vsoftmax,input_vto_copy_6⟩ := original_chunk5 rest b fit s4 input_vcat input_vcat_1 input_vmasked_fill input_vmm_1 input_vmm_3 input_vto_copy_6
  have initialRun : Trace (OriginalForward.backend rest) b (donor.take 313) s s5 :=
    pin (t0.concat (t1.concat (t2.concat (t3.concat (t4.concat t5))))) (by
      simp only [List.append_assoc]
      rfl)
  exact ⟨s5, OriginalForward.transport initialRun, input_vsoftmax⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.ReferenceScores
