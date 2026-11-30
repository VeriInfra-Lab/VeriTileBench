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

attribute [local irreducible] runOriginal48 runOriginal49 runOriginal50 runOriginal51

theorem original_chunk4_stages_48_51 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words47 : MemoryAs s "vsub_1" 8192 (fun _ => bf plus16))
    (keep_vmasked_fill_47 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_47 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_47 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_47 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_47 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_vcat_47 : MemoryAs s "vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original48.surfaceBody ++ (original49.surfaceBody ++ (original50.surfaceBody ++ (original51.surfaceBody)))) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack48 := runOriginal48 primitive 8192 s
  let s48 := pack48.val
  have trace48 : Trace (model primitive) b original48.surfaceBody s s48 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal48_exact).trans original48_shared.symm)
      ⟨pack48.property, safeOriginal48 primitive 8192 s b (fit "vmm_2" 81920 (by decide)) (by decide) (fit "vmul_17" 8192 (by decide))⟩
  have frame48 : ∀ (x : RegionName) (off : Nat), x≠"vmul_17" ∨ 8192≤off → s48.mem x off=s.mem x off :=
    frameOriginal48 primitive 8192 s
  have words48 : MemoryAs s48 "vmul_17" 8192 (fun _ => bf plus16) := stageWordsOriginal48 primitive 8192 s (by decide) keep_vmm_2_47
  have keep_vmasked_fill_48 : MemoryAs s48 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame48 (by decide) keep_vmasked_fill_47
  have keep_vmm_1_48 : MemoryAs s48 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame48 (by decide) keep_vmm_1_47
  have keep_vmm_2_48 : MemoryAs s48 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame48 (by decide) keep_vmm_2_47
  have keep_vmm_3_48 : MemoryAs s48 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame48 (by decide) keep_vmm_3_47
  have keep_vto_copy_6_48 : MemoryAs s48 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame48 (by decide) keep_vto_copy_6_47
  have keep_vcat_48 : MemoryAs s48 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) keep_vcat_47
  have keep_vsub_1_48 : MemoryAs s48 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) words47
  let pack49 := runOriginal49 primitive 8192 s48
  let s49 := pack49.val
  have trace49 : Trace (model primitive) b original49.surfaceBody s48 s49 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal49_exact).trans original49_shared.symm)
      ⟨pack49.property, safeOriginal49 primitive 8192 s48 b (fit "vmm_2" 81920 (by decide)) (by decide) (fit "vmul_18" 8192 (by decide))⟩
  have frame49 : ∀ (x : RegionName) (off : Nat), x≠"vmul_18" ∨ 8192≤off → s49.mem x off=s48.mem x off :=
    frameOriginal49 primitive 8192 s48
  have words49 : MemoryAs s49 "vmul_18" 8192 (fun _ => bf plus16) := stageWordsOriginal49 primitive 8192 s48 (by decide) keep_vmm_2_48
  have keep_vmasked_fill_49 : MemoryAs s49 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame49 (by decide) keep_vmasked_fill_48
  have keep_vmm_1_49 : MemoryAs s49 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame49 (by decide) keep_vmm_1_48
  have keep_vmm_3_49 : MemoryAs s49 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame49 (by decide) keep_vmm_3_48
  have keep_vto_copy_6_49 : MemoryAs s49 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vto_copy_6_48
  have keep_vcat_49 : MemoryAs s49 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vcat_48
  have keep_vsub_1_49 : MemoryAs s49 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vsub_1_48
  have keep_vmul_17_49 : MemoryAs s49 "vmul_17" 8192 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) words48
  let pack50 := runOriginal50 primitive 8192 s49
  let s50 := pack50.val
  have trace50 : Trace (model primitive) b original50.surfaceBody s49 s50 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal50_exact).trans original50_shared.symm)
      ⟨pack50.property, safeOriginal50 primitive 8192 s49 b (fit "vmul_17" 8192 (by decide)) (fit "vmul_18" 8192 (by decide)) (by decide) (fit "vadd_5" 8192 (by decide))⟩
  have frame50 : ∀ (x : RegionName) (off : Nat), x≠"vadd_5" ∨ 8192≤off → s50.mem x off=s49.mem x off :=
    frameOriginal50 primitive 8192 s49
  have words50 : MemoryAs s50 "vadd_5" 8192 (fun _ => bf plus16) := stageWordsOriginal50 primitive 8192 s49 (by decide) keep_vmul_17_49 words49
  have keep_vmasked_fill_50 : MemoryAs s50 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame50 (by decide) keep_vmasked_fill_49
  have keep_vmm_1_50 : MemoryAs s50 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame50 (by decide) keep_vmm_1_49
  have keep_vmm_3_50 : MemoryAs s50 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame50 (by decide) keep_vmm_3_49
  have keep_vto_copy_6_50 : MemoryAs s50 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vto_copy_6_49
  have keep_vcat_50 : MemoryAs s50 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vcat_49
  have keep_vsub_1_50 : MemoryAs s50 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vsub_1_49
  let pack51 := runOriginal51 primitive 16384 s50
  let s51 := pack51.val
  have trace51 : Trace (model primitive) b original51.surfaceBody s50 s51 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal51_exact).trans original51_shared.symm)
      ⟨pack51.property, safeOriginal51 primitive 16384 s50 b (fit "vsub_1" 8192 (by decide)) (fit "vadd_5" 8192 (by decide)) (by decide) (fit "vcat_1" 16384 (by decide))⟩
  have frame51 : ∀ (x : RegionName) (off : Nat), x≠"vcat_1" ∨ 16384≤off → s51.mem x off=s50.mem x off :=
    frameOriginal51 primitive 16384 s50
  have words51 : MemoryAs s51 "vcat_1" 16384 (fun _ => bf plus16) := stageWordsOriginal51 primitive 16384 s50 (by decide) keep_vsub_1_50 words50
  have keep_vmasked_fill_51 : MemoryAs s51 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame51 (by decide) keep_vmasked_fill_50
  have keep_vmm_1_51 : MemoryAs s51 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame51 (by decide) keep_vmm_1_50
  have keep_vmm_3_51 : MemoryAs s51 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame51 (by decide) keep_vmm_3_50
  have keep_vto_copy_6_51 : MemoryAs s51 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame51 (by decide) keep_vto_copy_6_50
  have keep_vcat_51 : MemoryAs s51 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame51 (by decide) keep_vcat_50
  exact ⟨s51,trace48.concat (trace49.concat (trace50.concat (trace51))),keep_vcat_51,words51,keep_vmasked_fill_51,keep_vmm_1_51,keep_vmm_3_51,keep_vto_copy_6_51⟩

#axiomsClean original_chunk4_stages_48_51

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
