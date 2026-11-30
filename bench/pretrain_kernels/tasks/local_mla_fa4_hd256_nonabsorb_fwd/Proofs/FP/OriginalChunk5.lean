import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage52
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage53
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage54
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage55
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage56
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage57
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk5Stage58

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_chunk5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original52.surfaceBody ++ (original53.surfaceBody ++ (original54.surfaceBody ++ (original55.surfaceBody ++ (original56.surfaceBody ++ (original57.surfaceBody ++ (original58.surfaceBody))))))) s t ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vsoftmax" 262144 (fun _=>fp nan32) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨s52,trace52,words52,keep_vcat_1_52,keep_vmasked_fill_52,keep_vmm_3_52,keep_vto_copy_6_52⟩ :=
    original_score_stage_52 rest b fit s
      mem_vcat mem_vcat_1 mem_vmasked_fill mem_vmm_1 mem_vmm_3 mem_vto_copy_6
  obtain ⟨s53,trace53,words53,keep_vmasked_fill_53,keep_vmm_3_53,keep_vto_copy_6_53,keep_vcat_2_53⟩ :=
    original_score_stage_53 rest b fit s52
      words52 keep_vcat_1_52 keep_vmasked_fill_52 keep_vmm_3_52 keep_vto_copy_6_52
  obtain ⟨s54,trace54,keep_vmasked_fill_54,keep_vmm_3_54,keep_vto_copy_6_54,words54⟩ :=
    original_score_stage_54 rest b fit s53
      words53 keep_vmasked_fill_53 keep_vmm_3_53 keep_vto_copy_6_53 keep_vcat_2_53
  obtain ⟨s55,trace55,words55,keep_vmasked_fill_55,keep_vmm_3_55,keep_vto_copy_6_55⟩ :=
    original_score_stage_55 rest b fit s54
      keep_vmasked_fill_54 keep_vmm_3_54 keep_vto_copy_6_54 words54
  obtain ⟨s56,trace56,words56,keep_vmm_3_56,keep_vto_copy_6_56⟩ :=
    original_score_stage_56 rest b fit s55
      words55 keep_vmasked_fill_55 keep_vmm_3_55 keep_vto_copy_6_55
  obtain ⟨s57,trace57,words57,keep_vmm_3_57,keep_vto_copy_6_57⟩ :=
    original_score_stage_57 rest b fit s56
      words56 keep_vmm_3_56 keep_vto_copy_6_56
  obtain ⟨s58,trace58,keep_vmm_3_58,words58,keep_vto_copy_6_58⟩ :=
    original_score_stage_58 rest b fit s57
      words57 keep_vmm_3_57 keep_vto_copy_6_57
  exact ⟨s58,trace52.concat (trace53.concat (trace54.concat (trace55.concat (trace56.concat (trace57.concat (trace58)))))),keep_vmm_3_58,words58,keep_vto_copy_6_58⟩
#axiomsClean original_chunk5

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
