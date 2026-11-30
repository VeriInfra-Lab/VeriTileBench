import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk4
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk5
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceForwardTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferencePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem execute (rest : Algebra Word) (s : State Word)
    (input_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (input_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (input_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (input_parameter2 : MemoryAs s "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (input_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (input_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (input_parameter5 : MemoryAs s "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (input_parameter6 : MemoryAs s "parameter6" 524288 (fun i=> fp zero32)) :
    ∃ t, Trace (model (witnessRest rest)) BufferBounds.bounds (Kernels.original.surfaceBody.take 313) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let b := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
  have fit : Fits b := witness_fits
  obtain ⟨s0,t0,input_input0,input_vadd,input_vadd_1,input_vmul_2,input_vmul_3,input_vmul_5,input_vmul_6,input_vto_copy⟩ := original_chunk0 rest b fit s input_input0 input_parameter0 input_parameter1 input_parameter2 input_parameter3 input_parameter4 input_parameter5 input_parameter6
  obtain ⟨s1,t1,input_input0,input_vmasked_fill,input_vto_copy,input_vto_copy_1,input_vto_copy_2,input_vto_copy_3,input_vto_copy_4,input_vto_copy_5,input_vto_copy_6⟩ := original_chunk1 rest b fit s0 input_input0 input_vadd input_vadd_1 input_vmul_2 input_vmul_3 input_vmul_5 input_vmul_6 input_vto_copy
  obtain ⟨s2,t2,input_input0,input_vmasked_fill,input_vmm_1,input_vto_copy_3,input_vto_copy_4,input_vto_copy_5,input_vto_copy_6⟩ := original_chunk2 rest b fit s1 input_input0 input_vmasked_fill input_vto_copy input_vto_copy_1 input_vto_copy_2 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s3,t3,input_vmasked_fill,input_vmm_1,input_vmm_2,input_vmm_3,input_vto_copy_6⟩ := original_chunk3 rest b fit s2 input_input0 input_vmasked_fill input_vmm_1 input_vto_copy_3 input_vto_copy_4 input_vto_copy_5 input_vto_copy_6
  obtain ⟨s4,t4,input_vcat,input_vcat_1,input_vmasked_fill,input_vmm_1,input_vmm_3,input_vto_copy_6⟩ := original_chunk4 rest b fit s3 input_vmasked_fill input_vmm_1 input_vmm_2 input_vmm_3 input_vto_copy_6
  obtain ⟨s5,t5,input_vmm_3,input_vsoftmax,input_vto_copy_6⟩ := original_chunk5 rest b fit s4 input_vcat input_vcat_1 input_vmasked_fill input_vmm_1 input_vmm_3 input_vto_copy_6
  have source : Trace (model (witnessRest rest)) b
      (ReferenceForwardTransfer.oldBody.take 313) s s5 := by
    exact t0.concat (t1.concat (t2.concat (t3.concat (t4.concat t5))))
  exact ⟨s5, ReferenceForwardTransfer.execute (model (witnessRest rest)) s s5 source, input_vsoftmax⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferencePrefix
