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

attribute [local irreducible] runOriginal55 in
private theorem original_score_stage_55_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (keep_vmasked_fill_54 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_54 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_54 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (words54 : MemoryAs s "vbmm" 262144 (fun _=>bf positiveInf16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthOriginal55 rows).surfaceBody s t ∧
      MemoryAs t "vmul_19" rows (fun a=>bf positiveInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack55 := runOriginal55 stageModel rows s
  let s55 := pack55.val
  have trace55 : Trace (model primitive) b (widthOriginal55 rows).surfaceBody s s55 :=
    ⟨pack55.property, safeOriginal55 stageModel rows s b (fit "vbmm" 262144 (by decide)) rowsFit (rowsFit.trans (fit "vmul_19" 262144 (by decide)))⟩
  have frame55 : ∀ (x : RegionName) (off : Nat), x≠"vmul_19" ∨ rows≤off → s55.mem x off=s.mem x off :=
    frameOriginal55 stageModel rows s
  have words55 : MemoryAs s55 "vmul_19" rows (fun a=>bf positiveInf16) := stageWordsOriginal55 stageModel rows s rowsFit words54
  have keep_vmasked_fill_55 : MemoryAs s55 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame55 (by decide) keep_vmasked_fill_54
  have keep_vmm_3_55 : MemoryAs s55 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame55 (by decide) keep_vmm_3_54
  have keep_vto_copy_6_55 : MemoryAs s55 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame55 (by decide) keep_vto_copy_6_54
  exact ⟨s55,trace55,words55,keep_vmasked_fill_55,keep_vmm_3_55,keep_vto_copy_6_55⟩

theorem original_score_stage_55 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (keep_vmasked_fill_54 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_3_54 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_54 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (words54 : MemoryAs s "vbmm" 262144 (fun _=>bf positiveInf16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original55.surfaceBody s t ∧
      MemoryAs t "vmul_19" 262144 (fun a=>bf positiveInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,words55,keep_vmasked_fill_55,keep_vmm_3_55,keep_vto_copy_6_55⟩ :=
    original_score_stage_55_at rest b fit 262144 (Nat.le_refl _) s
      keep_vmasked_fill_54 keep_vmm_3_54 keep_vto_copy_6_54 words54
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody widthOriginal55_exact)) ran,words55,keep_vmasked_fill_55,keep_vmm_3_55,keep_vto_copy_6_55⟩

#axiomsClean original_score_stage_55

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
