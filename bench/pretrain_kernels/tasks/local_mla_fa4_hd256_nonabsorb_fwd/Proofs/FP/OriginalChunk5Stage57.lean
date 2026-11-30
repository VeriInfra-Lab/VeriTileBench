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

attribute [local irreducible] runOriginal57 in
private theorem original_score_stage_57_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (words56 : MemoryAs s "vadd_6" 262144 (fun a=>bf positiveInf16))
    (keep_vmm_3_56 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_56 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthOriginal57 rows).surfaceBody s t ∧
      MemoryAs t "vto_copy_20" rows (fun a=>fp positiveInfinity) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack57 := runOriginal57 primitive rows s
  let s57 := pack57.val
  have trace57 : Trace (model primitive) b (NonAbsorbWideScore.widthOriginal57 rows).surfaceBody s s57 :=
    ⟨pack57.property, safeOriginal57 primitive rows s b (fit "vadd_6" 262144 (by decide)) rowsFit (rowsFit.trans (fit "vto_copy_20" 262144 (by decide)))⟩
  have frame57 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_20" ∨ rows≤off → s57.mem x off=s.mem x off :=
    frameOriginal57 primitive rows s
  have words57 : MemoryAs s57 "vto_copy_20" rows (fun a=>fp positiveInfinity) := stageWordsOriginal57 primitive rows s rowsFit words56
  have keep_vmm_3_57 : MemoryAs s57 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame57 (by decide) keep_vmm_3_56
  have keep_vto_copy_6_57 : MemoryAs s57 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame57 (by decide) keep_vto_copy_6_56
  exact ⟨s57,trace57,words57,keep_vmm_3_57,keep_vto_copy_6_57⟩

theorem original_score_stage_57 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words56 : MemoryAs s "vadd_6" 262144 (fun a=>bf positiveInf16))
    (keep_vmm_3_56 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_56 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original57.surfaceBody s t ∧
      MemoryAs t "vto_copy_20" 262144 (fun a=>fp positiveInfinity) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,words57,keep_vmm_3_57,keep_vto_copy_6_57⟩ :=
    original_score_stage_57_at rest b fit 262144 (Nat.le_refl _) s
      words56 keep_vmm_3_56 keep_vto_copy_6_56
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal57_exact).trans original57_shared.symm) ran,words57,keep_vmm_3_57,keep_vto_copy_6_57⟩

#axiomsClean original_score_stage_57

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
