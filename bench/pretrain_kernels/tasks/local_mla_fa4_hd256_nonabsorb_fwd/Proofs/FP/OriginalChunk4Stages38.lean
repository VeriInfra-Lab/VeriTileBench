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

attribute [local irreducible] runOriginal38 runOriginal39 runOriginal40

theorem original_chunk4_stages_38_40 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original38.surfaceBody ++ (original39.surfaceBody ++ (original40.surfaceBody))) s t ∧
      MemoryAs t "vsub" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack38 := runOriginal38 stageModel 65536 s
  let s38 := pack38.val
  have trace38 : Trace (model primitive) b original38.surfaceBody s s38 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthOriginal38_exact)
      ⟨pack38.property, safeOriginal38 stageModel 65536 s b (fit "vmm_1" 524288 (by decide)) (by decide) (fit "vmul_11" 65536 (by decide))⟩
  have frame38 : ∀ (x : RegionName) (off : Nat), x≠"vmul_11" ∨ 65536≤off → s38.mem x off=s.mem x off :=
    frameOriginal38 stageModel 65536 s
  have words38 : MemoryAs s38 "vmul_11" 65536 (fun _ => bf plus16) := stageWordsOriginal38 stageModel 65536 s (by decide) mem_vmm_1
  have keep_vmasked_fill_38 : MemoryAs s38 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame38 (by decide) mem_vmasked_fill
  have keep_vmm_1_38 : MemoryAs s38 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame38 (by decide) mem_vmm_1
  have keep_vmm_2_38 : MemoryAs s38 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame38 (by decide) mem_vmm_2
  have keep_vmm_3_38 : MemoryAs s38 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame38 (by decide) mem_vmm_3
  have keep_vto_copy_6_38 : MemoryAs s38 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame38 (by decide) mem_vto_copy_6
  let pack39 := runOriginal39 stageModel 65536 s38
  let s39 := pack39.val
  have trace39 : Trace (model primitive) b original39.surfaceBody s38 s39 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthOriginal39_exact)
      ⟨pack39.property, safeOriginal39 stageModel 65536 s38 b (fit "vmm_1" 524288 (by decide)) (by decide) (fit "vmul_12" 65536 (by decide))⟩
  have frame39 : ∀ (x : RegionName) (off : Nat), x≠"vmul_12" ∨ 65536≤off → s39.mem x off=s38.mem x off :=
    frameOriginal39 stageModel 65536 s38
  have words39 : MemoryAs s39 "vmul_12" 65536 (fun _ => bf plus16) := stageWordsOriginal39 stageModel 65536 s38 (by decide) keep_vmm_1_38
  have keep_vmasked_fill_39 : MemoryAs s39 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame39 (by decide) keep_vmasked_fill_38
  have keep_vmm_1_39 : MemoryAs s39 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame39 (by decide) keep_vmm_1_38
  have keep_vmm_2_39 : MemoryAs s39 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame39 (by decide) keep_vmm_2_38
  have keep_vmm_3_39 : MemoryAs s39 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame39 (by decide) keep_vmm_3_38
  have keep_vto_copy_6_39 : MemoryAs s39 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame39 (by decide) keep_vto_copy_6_38
  have keep_vmul_11_39 : MemoryAs s39 "vmul_11" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) words38
  let pack40 := runOriginal40 primitive 65536 s39
  let s40 := pack40.val
  have trace40 : Trace (model primitive) b original40.surfaceBody s39 s40 := by
    exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal40_exact).trans original40_shared.symm)
      ⟨pack40.property, safeOriginal40 primitive 65536 s39 b (fit "vmul_11" 65536 (by decide)) (fit "vmul_12" 65536 (by decide)) (by decide) (fit "vsub" 65536 (by decide))⟩
  have frame40 : ∀ (x : RegionName) (off : Nat), x≠"vsub" ∨ 65536≤off → s40.mem x off=s39.mem x off :=
    frameOriginal40 primitive 65536 s39
  have words40 : MemoryAs s40 "vsub" 65536 (fun _ => bf plus16) := stageWordsOriginal40 primitive 65536 s39 (by decide) keep_vmul_11_39 words39
  have keep_vmasked_fill_40 : MemoryAs s40 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame40 (by decide) keep_vmasked_fill_39
  have keep_vmm_1_40 : MemoryAs s40 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame40 (by decide) keep_vmm_1_39
  have keep_vmm_2_40 : MemoryAs s40 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame40 (by decide) keep_vmm_2_39
  have keep_vmm_3_40 : MemoryAs s40 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame40 (by decide) keep_vmm_3_39
  have keep_vto_copy_6_40 : MemoryAs s40 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame40 (by decide) keep_vto_copy_6_39
  exact ⟨s40,trace38.concat (trace39.concat (trace40)),words40,keep_vmasked_fill_40,keep_vmm_1_40,keep_vmm_2_40,keep_vmm_3_40,keep_vto_copy_6_40⟩

#axiomsClean original_chunk4_stages_38_40

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
