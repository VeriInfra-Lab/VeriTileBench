import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stages38
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stages41
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stages45
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk4Stages48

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

theorem original_chunk4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original38.surfaceBody ++
      (original39.surfaceBody ++
      (original40.surfaceBody ++
      (original41.surfaceBody ++
      (original42.surfaceBody ++
      (original43.surfaceBody ++
      (original44.surfaceBody ++
      (original45.surfaceBody ++
      (original46.surfaceBody ++
      (original47.surfaceBody ++
      (original48.surfaceBody ++
      (original49.surfaceBody ++
      (original50.surfaceBody ++
      (original51.surfaceBody)))))))))))))) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨end0,run0,words40,keep_vmasked_fill_40,keep_vmm_1_40,keep_vmm_2_40,keep_vmm_3_40,keep_vto_copy_6_40⟩ :=
     original_chunk4_stages_38_40 rest b fit s mem_vmasked_fill mem_vmm_1 mem_vmm_2 mem_vmm_3 mem_vto_copy_6
  obtain ⟨end1,run1,words44,keep_vmasked_fill_44,keep_vmm_1_44,keep_vmm_2_44,keep_vmm_3_44,keep_vto_copy_6_44⟩ :=
     original_chunk4_stages_41_44 rest b fit end0 words40 keep_vmasked_fill_40 keep_vmm_1_40 keep_vmm_2_40 keep_vmm_3_40 keep_vto_copy_6_40
  obtain ⟨end2,run2,words47,keep_vmasked_fill_47,keep_vmm_1_47,keep_vmm_2_47,keep_vmm_3_47,keep_vto_copy_6_47,keep_vcat_47⟩ :=
     original_chunk4_stages_45_47 rest b fit end1 words44 keep_vmasked_fill_44 keep_vmm_1_44 keep_vmm_2_44 keep_vmm_3_44 keep_vto_copy_6_44
  obtain ⟨end3,run3,keep_vcat_51,words51,keep_vmasked_fill_51,keep_vmm_1_51,keep_vmm_3_51,keep_vto_copy_6_51⟩ :=
     original_chunk4_stages_48_51 rest b fit end2 words47 keep_vmasked_fill_47 keep_vmm_1_47 keep_vmm_2_47 keep_vmm_3_47 keep_vto_copy_6_47 keep_vcat_47
  refine ⟨end3,?_, keep_vcat_51,words51,keep_vmasked_fill_51,keep_vmm_1_51,keep_vmm_3_51,keep_vto_copy_6_51⟩
  simpa only [List.append_assoc] using run0.concat (run1.concat (run2.concat run3))

#axiomsClean original_chunk4

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
