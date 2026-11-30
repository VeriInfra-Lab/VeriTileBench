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

private theorem concat44_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 131072) (s : State Word)
    (words43 : MemoryAs s "vadd_4" 65536 (fun _ => bf plus16))
    (keep_vmasked_fill_43 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_43 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_43 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_43 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_43 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_vsub_43 : MemoryAs s "vsub" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthOriginal44 rows).surfaceBody s t ∧
      MemoryAs t "vcat" rows (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack44 := runOriginal44 primitive rows s
  let s44 := pack44.val
  have trace44 : Trace (model primitive) b (NonAbsorbWideScore.widthOriginal44 rows).surfaceBody s s44 :=
    ⟨pack44.property, safeOriginal44 primitive rows s b (fit "vsub" 65536 (by decide))
      (fit "vadd_4" 65536 (by decide)) rowsFit (rowsFit.trans (fit "vcat" 131072 (by decide)))⟩
  have frame44 : ∀ (x : RegionName) (off : Nat), x≠"vcat" ∨ rows≤off → s44.mem x off=s.mem x off :=
    frameOriginal44 primitive rows s
  have words44 : MemoryAs s44 "vcat" rows (fun _ => bf plus16) := stageWordsOriginal44 primitive rows s rowsFit keep_vsub_43 words43
  have keep_vmasked_fill_44 : MemoryAs s44 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame44 (by decide) keep_vmasked_fill_43
  have keep_vmm_1_44 : MemoryAs s44 "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame44 (by decide) keep_vmm_1_43
  have keep_vmm_2_44 : MemoryAs s44 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame44 (by decide) keep_vmm_2_43
  have keep_vmm_3_44 : MemoryAs s44 "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) :=
    memory_preserve frame44 (by decide) keep_vmm_3_43
  have keep_vto_copy_6_44 : MemoryAs s44 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame44 (by decide) keep_vto_copy_6_43
  exact ⟨s44,trace44,words44,keep_vmasked_fill_44,keep_vmm_1_44,keep_vmm_2_44,keep_vmm_3_44,keep_vto_copy_6_44⟩

theorem original_chunk4_stages_41_44_step_44 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words43 : MemoryAs s "vadd_4" 65536 (fun _ => bf plus16))
    (keep_vmasked_fill_43 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_43 : MemoryAs s "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_vmm_2_43 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_43 : MemoryAs s "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))))
    (keep_vto_copy_6_43 : MemoryAs s "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_vsub_43 : MemoryAs s "vsub" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b original44.surfaceBody s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun a=>bf (headLane Bool.false (decide (a%448=0)))) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t,ran,cat,masked,q,kv,k,value⟩ := concat44_at rest b fit 131072 (Nat.le_refl _) s
    words43 keep_vmasked_fill_43 keep_vmm_1_43 keep_vmm_2_43 keep_vmm_3_43 keep_vto_copy_6_43 keep_vsub_43
  refine ⟨t,?_,cat,masked,q,kv,k,value⟩
  exact trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal44_exact).trans
    original44_shared.symm) ran

#axiomsClean original_chunk4_stages_41_44_step_44

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
