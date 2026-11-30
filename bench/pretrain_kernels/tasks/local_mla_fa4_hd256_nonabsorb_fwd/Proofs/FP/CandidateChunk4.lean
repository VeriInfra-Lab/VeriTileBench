import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4Stages35
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4Stages38
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4Stages42
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4Stages45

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

theorem candidate_chunk4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vmm_2 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate35.surfaceBody ++
      (candidate36.surfaceBody ++
      (candidate37.surfaceBody ++
      (candidate38.surfaceBody ++
      (candidate39.surfaceBody ++
      (candidate40.surfaceBody ++
      (candidate41.surfaceBody ++
      (candidate42.surfaceBody ++
      (candidate43.surfaceBody ++
      (candidate44.surfaceBody ++
      (candidate45.surfaceBody ++
      (candidate46.surfaceBody ++
      (candidate47.surfaceBody ++
      (candidate48.surfaceBody)))))))))))))) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨end0,run0,words37,keep_candidate_vmm_1_37,keep_candidate_vmm_2_37,keep_candidate_vto_copy_19_37,keep_candidate_vto_copy_5_37,keep_candidate_vto_copy_6_37⟩ :=
     candidate_chunk4_stages_35_37 rest b fit s mem_candidate_vmm_1 mem_candidate_vmm_2 mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6
  obtain ⟨end1,run1,words41,keep_candidate_vmm_1_41,keep_candidate_vmm_2_41,keep_candidate_vto_copy_19_41,keep_candidate_vto_copy_5_41,keep_candidate_vto_copy_6_41⟩ :=
     candidate_chunk4_stages_38_41 rest b fit end0 words37 keep_candidate_vmm_1_37 keep_candidate_vmm_2_37 keep_candidate_vto_copy_19_37 keep_candidate_vto_copy_5_37 keep_candidate_vto_copy_6_37
  obtain ⟨end2,run2,words44,keep_candidate_vmm_1_44,keep_candidate_vmm_2_44,keep_candidate_vto_copy_19_44,keep_candidate_vto_copy_5_44,keep_candidate_vto_copy_6_44,keep_candidate_vcat_44⟩ :=
     candidate_chunk4_stages_42_44 rest b fit end1 words41 keep_candidate_vmm_1_41 keep_candidate_vmm_2_41 keep_candidate_vto_copy_19_41 keep_candidate_vto_copy_5_41 keep_candidate_vto_copy_6_41
  obtain ⟨end3,run3,keep_candidate_vcat_48,words48,keep_candidate_vmm_1_48,keep_candidate_vto_copy_19_48,keep_candidate_vto_copy_5_48,keep_candidate_vto_copy_6_48⟩ :=
     candidate_chunk4_stages_45_48 rest b fit end2 words44 keep_candidate_vmm_1_44 keep_candidate_vmm_2_44 keep_candidate_vto_copy_19_44 keep_candidate_vto_copy_5_44 keep_candidate_vto_copy_6_44 keep_candidate_vcat_44
  refine ⟨end3,?_, keep_candidate_vcat_48,words48,keep_candidate_vmm_1_48,keep_candidate_vto_copy_19_48,keep_candidate_vto_copy_5_48,keep_candidate_vto_copy_6_48⟩
  simpa only [List.append_assoc] using run0.concat (run1.concat (run2.concat run3))

#axiomsClean candidate_chunk4

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
