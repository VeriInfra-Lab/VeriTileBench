import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stage41Trace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stage42Trace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stage43Trace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stage44Trace

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_chunk4_stages_41_44 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words40 : MemoryAs s "vsub" 65536 (fun _ => bf plus16))
    (keep_vmasked_fill_40 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_40 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_40 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_40 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_40 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original41.surfaceBody ++ (original42.surfaceBody ++ (original43.surfaceBody ++ (original44.surfaceBody)))) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨s41,trace41,words41,keep_vmasked_fill_41,keep_vmm_1_41,keep_vmm_2_41,keep_vmm_3_41,keep_vto_copy_6_41,keep_vsub_41⟩ :=
    original_chunk4_stages_41_44_step_41 rest b fit s words40 keep_vmasked_fill_40 keep_vmm_1_40 keep_vmm_2_40 keep_vmm_3_40 keep_vto_copy_6_40
  obtain ⟨s42,trace42,words42,keep_vmasked_fill_42,keep_vmm_1_42,keep_vmm_2_42,keep_vmm_3_42,keep_vto_copy_6_42,keep_vsub_42,keep_vmul_13_42⟩ :=
    original_chunk4_stages_41_44_step_42 rest b fit s41 words41 keep_vmasked_fill_41 keep_vmm_1_41 keep_vmm_2_41 keep_vmm_3_41 keep_vto_copy_6_41 keep_vsub_41
  obtain ⟨s43,trace43,words43,keep_vmasked_fill_43,keep_vmm_1_43,keep_vmm_2_43,keep_vmm_3_43,keep_vto_copy_6_43,keep_vsub_43⟩ :=
    original_chunk4_stages_41_44_step_43 rest b fit s42 words42 keep_vmasked_fill_42 keep_vmm_1_42 keep_vmm_2_42 keep_vmm_3_42 keep_vto_copy_6_42 keep_vsub_42 keep_vmul_13_42
  obtain ⟨s44,trace44,words44,keep_vmasked_fill_44,keep_vmm_1_44,keep_vmm_2_44,keep_vmm_3_44,keep_vto_copy_6_44⟩ :=
    original_chunk4_stages_41_44_step_44 rest b fit s43 words43 keep_vmasked_fill_43 keep_vmm_1_43 keep_vmm_2_43 keep_vmm_3_43 keep_vto_copy_6_43 keep_vsub_43
  exact ⟨s44,trace41.concat (trace42.concat (trace43.concat (trace44))),words44,keep_vmasked_fill_44,keep_vmm_1_44,keep_vmm_2_44,keep_vmm_3_44,keep_vto_copy_6_44⟩

#axiomsClean original_chunk4_stages_41_44

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
