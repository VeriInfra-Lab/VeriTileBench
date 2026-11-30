import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalRotaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original40Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original43Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original44Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original45Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original46Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original47Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original48Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original49Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original50Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original51Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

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

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code renamed : List ComputeStmt} {s t : State Word}
    (same : code = renamed) (verified : Trace M b code s t) :
    Trace M b renamed s t := same ▸ verified

attribute [local irreducible] runOriginal45 runOriginal46 runOriginal47

theorem original_chunk4_stages_45_47 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words44 : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (keep_vmasked_fill_44 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_44 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_44 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_44 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_44 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original45.surfaceBody ++ (original46.surfaceBody ++ (original47.surfaceBody))) s t ∧
      MemoryAs t "vsub_1" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack45 := runOriginal45 primitive 8192 s
  let s45 := pack45.val
  have trace45 : Trace (model primitive) b original45.surfaceBody s s45 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal45_exact).trans original45_shared.symm)
      ⟨pack45.property, safeOriginal45 primitive 8192 s b (fit "vmm_2" 81920 (by decide)) (by decide) (fit "vmul_15" 8192 (by decide))⟩
  have frame45 : ∀ (x : RegionName) (off : Nat), x≠"vmul_15" ∨ 8192≤off → s45.mem x off=s.mem x off :=
    frameOriginal45 primitive 8192 s
  have words45 : MemoryAs s45 "vmul_15" 8192 (fun _ => bf plus16) := stageWordsOriginal45 primitive 8192 s (by decide) keep_vmm_2_44
  have keep_vmasked_fill_45 : MemoryAs s45 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame45 (by decide) keep_vmasked_fill_44
  have keep_vmm_1_45 : MemoryAs s45 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame45 (by decide) keep_vmm_1_44
  have keep_vmm_2_45 : MemoryAs s45 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame45 (by decide) keep_vmm_2_44
  have keep_vmm_3_45 : MemoryAs s45 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame45 (by decide) keep_vmm_3_44
  have keep_vto_copy_6_45 : MemoryAs s45 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame45 (by decide) keep_vto_copy_6_44
  have keep_vcat_45 : MemoryAs s45 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) words44
  let pack46 := runOriginal46 primitive 8192 s45
  let s46 := pack46.val
  have trace46 : Trace (model primitive) b original46.surfaceBody s45 s46 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal46_exact).trans original46_shared.symm)
      ⟨pack46.property, safeOriginal46 primitive 8192 s45 b (fit "vmm_2" 81920 (by decide)) (by decide) (fit "vmul_16" 8192 (by decide))⟩
  have frame46 : ∀ (x : RegionName) (off : Nat), x≠"vmul_16" ∨ 8192≤off → s46.mem x off=s45.mem x off :=
    frameOriginal46 primitive 8192 s45
  have words46 : MemoryAs s46 "vmul_16" 8192 (fun _ => bf plus16) := stageWordsOriginal46 primitive 8192 s45 (by decide) keep_vmm_2_45
  have keep_vmasked_fill_46 : MemoryAs s46 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame46 (by decide) keep_vmasked_fill_45
  have keep_vmm_1_46 : MemoryAs s46 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame46 (by decide) keep_vmm_1_45
  have keep_vmm_2_46 : MemoryAs s46 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame46 (by decide) keep_vmm_2_45
  have keep_vmm_3_46 : MemoryAs s46 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame46 (by decide) keep_vmm_3_45
  have keep_vto_copy_6_46 : MemoryAs s46 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame46 (by decide) keep_vto_copy_6_45
  have keep_vcat_46 : MemoryAs s46 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_vcat_45
  have keep_vmul_15_46 : MemoryAs s46 "vmul_15" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) words45
  let pack47 := runOriginal47 primitive 8192 s46
  let s47 := pack47.val
  have trace47 : Trace (model primitive) b original47.surfaceBody s46 s47 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal47_exact).trans original47_shared.symm)
      ⟨pack47.property, safeOriginal47 primitive 8192 s46 b (fit "vmul_15" 8192 (by decide)) (fit "vmul_16" 8192 (by decide)) (by decide) (fit "vsub_1" 8192 (by decide))⟩
  have frame47 : ∀ (x : RegionName) (off : Nat), x≠"vsub_1" ∨ 8192≤off → s47.mem x off=s46.mem x off :=
    frameOriginal47 primitive 8192 s46
  have words47 : MemoryAs s47 "vsub_1" 8192 (fun _ => bf plus16) := stageWordsOriginal47 primitive 8192 s46 (by decide) keep_vmul_15_46 words46
  have keep_vmasked_fill_47 : MemoryAs s47 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame47 (by decide) keep_vmasked_fill_46
  have keep_vmm_1_47 : MemoryAs s47 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame47 (by decide) keep_vmm_1_46
  have keep_vmm_2_47 : MemoryAs s47 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame47 (by decide) keep_vmm_2_46
  have keep_vmm_3_47 : MemoryAs s47 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame47 (by decide) keep_vmm_3_46
  have keep_vto_copy_6_47 : MemoryAs s47 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame47 (by decide) keep_vto_copy_6_46
  have keep_vcat_47 : MemoryAs s47 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_vcat_46
  exact ⟨s47,trace45.concat (trace46.concat (trace47)),words47,keep_vmasked_fill_47,keep_vmm_1_47,keep_vmm_2_47,keep_vmm_3_47,keep_vto_copy_6_47,keep_vcat_47⟩

#axiomsClean original_chunk4_stages_45_47

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
