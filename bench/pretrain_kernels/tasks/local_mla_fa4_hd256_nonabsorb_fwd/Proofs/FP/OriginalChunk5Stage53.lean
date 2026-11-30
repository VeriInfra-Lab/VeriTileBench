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

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code pinned : List ComputeStmt} {s t : State Word}
    (same : code = pinned) (ran : Trace M b code s t) :
    Trace M b pinned s t := same ▸ ran

attribute [local irreducible] runOriginal53At in
private theorem original_score_stage_53_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 524288) (s : State Word)
    (words52 : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vcat_1_52 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (keep_vmasked_fill_52 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_52 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_52 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthOriginal53 rows).surfaceBody s t ∧
      MemoryAs t "vcat_3" rows (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack53 := runOriginal53 stageModel rows s
  let s53 := pack53.val
  have trace53 : Trace (model primitive) b (widthOriginal53 rows).surfaceBody s s53 :=
    ⟨pack53.property, safeOriginal53 stageModel rows s b (fit "vmm_3" 917504 (by decide)) (fit "vcat_1" 16384 (by decide)) rowsFit (rowsFit.trans (fit "vcat_3" 524288 (by decide)))⟩
  have frame53 : ∀ (x : RegionName) (off : Nat), x≠"vcat_3" ∨ rows≤off → s53.mem x off=s.mem x off :=
    frameOriginal53 stageModel rows s
  have words53 : MemoryAs s53 "vcat_3" rows (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := stageWordsOriginal53 stageModel rows s keep_vmm_3_52 keep_vcat_1_52
  have keep_vmasked_fill_53 : MemoryAs s53 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame53 (by decide) keep_vmasked_fill_52
  have keep_vmm_3_53 : MemoryAs s53 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame53 (by decide) keep_vmm_3_52
  have keep_vto_copy_6_53 : MemoryAs s53 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame53 (by decide) keep_vto_copy_6_52
  have keep_vcat_2_53 : MemoryAs s53 "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame53 (by decide) words52
  exact ⟨s53,trace53,words53,keep_vmasked_fill_53,keep_vmm_3_53,keep_vto_copy_6_53,keep_vcat_2_53⟩

theorem original_score_stage_53 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words52 : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vcat_1_52 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (keep_vmasked_fill_52 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_52 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_52 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original53.surfaceBody s t ∧
      MemoryAs t "vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) := by
  obtain ⟨t,ran,words53,keep_vmasked_fill_53,keep_vmm_3_53,keep_vto_copy_6_53,keep_vcat_2_53⟩ :=
    original_score_stage_53_at rest b fit 524288 (Nat.le_refl _) s
      words52 keep_vcat_1_52 keep_vmasked_fill_52 keep_vmm_3_52 keep_vto_copy_6_52
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody widthOriginal53_exact)) ran,words53,keep_vmasked_fill_53,keep_vmm_3_53,keep_vto_copy_6_53,keep_vcat_2_53⟩

#axiomsClean original_score_stage_53

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
