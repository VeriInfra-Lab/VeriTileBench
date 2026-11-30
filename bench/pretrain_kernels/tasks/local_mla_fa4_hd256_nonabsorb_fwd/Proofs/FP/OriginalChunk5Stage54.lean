import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.HeadConcatValues
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original54ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Original55ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original58SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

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

theorem original_score_stage_54 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words53 : MemoryAs s "vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_vmasked_fill_53 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_53 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_53 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_vcat_2_53 : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0))))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original54.surfaceBody s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "vbmm" 262144 (fun _=>bf positiveInf16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s54, trace54, frame54, words54⟩ := runScoreOriginal54 stageModel b s keep_vcat_2_53 words53 (fit "vcat_2" 524288 (by decide)) (fit "vcat_3" 524288 (by decide)) (fit "vbmm" 262144 (by decide))
  have keep_vmasked_fill_54 : MemoryAs s54 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame54 (by decide) keep_vmasked_fill_53
  have keep_vmm_3_54 : MemoryAs s54 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame54 (by decide) keep_vmm_3_53
  have keep_vto_copy_6_54 : MemoryAs s54 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame54 (by decide) keep_vto_copy_6_53
  exact ⟨s54,trace54,keep_vmasked_fill_54,keep_vmm_3_54,keep_vto_copy_6_54,words54⟩

#axiomsClean original_score_stage_54

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
