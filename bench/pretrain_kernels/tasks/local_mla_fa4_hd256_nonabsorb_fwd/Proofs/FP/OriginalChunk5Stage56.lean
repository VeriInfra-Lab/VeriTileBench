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

attribute [local irreducible] runOriginal56 in
private theorem original_score_stage_56_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (words55 : MemoryAs s "vmul_19" 262144 (fun a=>bf positiveInf16))
    (keep_vmasked_fill_55 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_55 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_55 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthOriginal56 rows).surfaceBody s t ∧
      MemoryAs t "vadd_6" rows (fun a=>bf positiveInf16) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack56 := runOriginal56 primitive rows s
  let s56 := pack56.val
  have trace56 : Trace (model primitive) b (NonAbsorbWideScore.widthOriginal56 rows).surfaceBody s s56 :=
    ⟨pack56.property, safeOriginal56 primitive rows s b (fit "vmul_19" 262144 (by decide)) (fit "vmasked_fill" 32768 (by decide)) rowsFit (rowsFit.trans (fit "vadd_6" 262144 (by decide)))⟩
  have frame56 : ∀ (x : RegionName) (off : Nat), x≠"vadd_6" ∨ rows≤off → s56.mem x off=s.mem x off :=
    frameOriginal56 primitive rows s
  have words56 : MemoryAs s56 "vadd_6" rows (fun a=>bf positiveInf16) := stageWordsOriginal56 primitive rows s rowsFit words55 keep_vmasked_fill_55
  have keep_vmm_3_56 : MemoryAs s56 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame56 (by decide) keep_vmm_3_55
  have keep_vto_copy_6_56 : MemoryAs s56 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame56 (by decide) keep_vto_copy_6_55
  exact ⟨s56,trace56,words56,keep_vmm_3_56,keep_vto_copy_6_56⟩

theorem original_score_stage_56 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words55 : MemoryAs s "vmul_19" 262144 (fun a=>bf positiveInf16))
    (keep_vmasked_fill_55 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_55 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_55 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original56.surfaceBody s t ∧
      MemoryAs t "vadd_6" 262144 (fun a=>bf positiveInf16) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,words56,keep_vmm_3_56,keep_vto_copy_6_56⟩ :=
    original_score_stage_56_at rest b fit 262144 (Nat.le_refl _) s
      words55 keep_vmasked_fill_55 keep_vmm_3_55 keep_vto_copy_6_55
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal56_exact).trans original56_shared.symm) ran,words56,keep_vmm_3_56,keep_vto_copy_6_56⟩

#axiomsClean original_score_stage_56

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
