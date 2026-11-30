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

attribute [local irreducible] runOriginal58 in
private theorem original_score_stage_58_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (words57 : MemoryAs s "vto_copy_20" 262144 (fun a=>fp positiveInfinity))
    (keep_vmm_3_57 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_57 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthOriginal58 rows).surfaceBody s t ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vsoftmax" rows (fun _=>fp nan32) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack58 := runOriginal58 primitive rows s
  let s58 := pack58.val
  have trace58 : Trace (model primitive) b (NonAbsorbWideScore.widthOriginal58 rows).surfaceBody s s58 :=
    ⟨pack58.property, safeOriginal58 primitive rows s b (fit "vto_copy_20" 262144 (by decide)) rowsFit (rowsFit.trans (fit "vsoftmax" 262144 (by decide)))⟩
  have frame58 : ∀ (x : RegionName) (off : Nat), x≠"vsoftmax" ∨ rows≤off → s58.mem x off=s.mem x off :=
    frameOriginal58 primitive rows s
  have words58 : MemoryAs s58 "vsoftmax" rows (fun _=>fp nan32) := stageWordsOriginal58 (projectionRest rest) rows s rowsFit words57
  have keep_vmm_3_58 : MemoryAs s58 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame58 (by decide) keep_vmm_3_57
  have keep_vto_copy_6_58 : MemoryAs s58 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame58 (by decide) keep_vto_copy_6_57
  exact ⟨s58,trace58,keep_vmm_3_58,words58,keep_vto_copy_6_58⟩

theorem original_score_stage_58 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words57 : MemoryAs s "vto_copy_20" 262144 (fun a=>fp positiveInfinity))
    (keep_vmm_3_57 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_57 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original58.surfaceBody s t ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vsoftmax" 262144 (fun _=>fp nan32) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,keep_vmm_3_58,words58,keep_vto_copy_6_58⟩ :=
    original_score_stage_58_at rest b fit 262144 (Nat.le_refl _) s
      words57 keep_vmm_3_57 keep_vto_copy_6_57
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal58_exact).trans original58_shared.symm) ran,keep_vmm_3_58,words58,keep_vto_copy_6_58⟩

#axiomsClean original_score_stage_58

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
