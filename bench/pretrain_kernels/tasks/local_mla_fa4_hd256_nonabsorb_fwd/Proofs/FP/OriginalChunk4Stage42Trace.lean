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

attribute [local irreducible] runOriginal41 runOriginal42 runOriginal43 runOriginal44

theorem original_chunk4_stages_41_44_step_42 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words41 : MemoryAs s "vmul_13" 65536 (fun _ => bf plus16))
    (keep_vmasked_fill_41 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_41 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_41 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_41 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_41 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_vsub_41 : MemoryAs s "vsub" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original42.surfaceBody s t ∧
      MemoryAs t "vmul_14" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "vsub" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "vmul_13" 65536 (fun _ => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack42 := runOriginal42 stageModel 65536 s
  let s42 := pack42.val
  have trace42 : Trace (model primitive) b original42.surfaceBody s s42 := by
    exact trace_at_source (congrArg ComputeKernel.surfaceBody widthOriginal42_exact)
      ⟨pack42.property, safeOriginal42 stageModel 65536 s b (fit "vmm_1" 524288 (by decide)) (by decide) (fit "vmul_14" 65536 (by decide))⟩
  have frame42 : ∀ (x : RegionName) (off : Nat), x≠"vmul_14" ∨ 65536≤off → s42.mem x off=s.mem x off :=
    frameOriginal42 stageModel 65536 s
  have words42 : MemoryAs s42 "vmul_14" 65536 (fun _ => bf plus16) := stageWordsOriginal42 stageModel 65536 s (by decide) keep_vmm_1_41
  have keep_vmasked_fill_42 : MemoryAs s42 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame42 (by decide) keep_vmasked_fill_41
  have keep_vmm_1_42 : MemoryAs s42 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame42 (by decide) keep_vmm_1_41
  have keep_vmm_2_42 : MemoryAs s42 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame42 (by decide) keep_vmm_2_41
  have keep_vmm_3_42 : MemoryAs s42 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame42 (by decide) keep_vmm_3_41
  have keep_vto_copy_6_42 : MemoryAs s42 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame42 (by decide) keep_vto_copy_6_41
  have keep_vsub_42 : MemoryAs s42 "vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) keep_vsub_41
  have keep_vmul_13_42 : MemoryAs s42 "vmul_13" 65536 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) words41
  exact ⟨s42,trace42,words42,keep_vmasked_fill_42,keep_vmm_1_42,keep_vmm_2_42,keep_vmm_3_42,keep_vto_copy_6_42,keep_vsub_42,keep_vmul_13_42⟩

#axiomsClean original_chunk4_stages_41_44_step_42

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
