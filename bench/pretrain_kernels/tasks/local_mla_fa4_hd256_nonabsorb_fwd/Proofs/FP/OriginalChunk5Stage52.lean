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

attribute [local irreducible] runOriginal52At in
private theorem original_score_stage_52_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 524288) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthOriginal52 rows).surfaceBody s t ∧
      MemoryAs t "vcat_2" rows (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack52 := runOriginal52 stageModel rows s
  let s52 := pack52.val
  have trace52 : Trace (model primitive) b (widthOriginal52 rows).surfaceBody s s52 :=
    ⟨pack52.property, safeOriginal52 stageModel rows s b (fit "vmm_1" 524288 (by decide)) (fit "vcat" 131072 (by decide)) rowsFit (rowsFit.trans (fit "vcat_2" 524288 (by decide)))⟩
  have frame52 : ∀ (x : RegionName) (off : Nat), x≠"vcat_2" ∨ rows≤off → s52.mem x off=s.mem x off :=
    frameOriginal52 stageModel rows s
  have words52 : MemoryAs s52 "vcat_2" rows (fun a=>bf (headLane Bool.true (decide (a%256=0)))) := stageWordsOriginal52 stageModel rows s mem_vmm_1 mem_vcat
  have keep_vcat_1_52 : MemoryAs s52 "vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame52 (by decide) mem_vcat_1
  have keep_vmasked_fill_52 : MemoryAs s52 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame52 (by decide) mem_vmasked_fill
  have keep_vmm_3_52 : MemoryAs s52 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame52 (by decide) mem_vmm_3
  have keep_vto_copy_6_52 : MemoryAs s52 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame52 (by decide) mem_vto_copy_6
  exact ⟨s52,trace52,words52,keep_vcat_1_52,keep_vmasked_fill_52,keep_vmm_3_52,keep_vto_copy_6_52⟩

theorem original_score_stage_52 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original52.surfaceBody s t ∧
      MemoryAs t "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,words52,keep_vcat_1_52,keep_vmasked_fill_52,keep_vmm_3_52,keep_vto_copy_6_52⟩ :=
    original_score_stage_52_at rest b fit 524288 (Nat.le_refl _) s
      mem_vcat mem_vcat_1 mem_vmasked_fill mem_vmm_1 mem_vmm_3 mem_vto_copy_6
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody widthOriginal52_exact)) ran,words52,keep_vcat_1_52,keep_vmasked_fill_52,keep_vmm_3_52,keep_vto_copy_6_52⟩

#axiomsClean original_score_stage_52

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
