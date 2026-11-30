import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleOriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MiddleOriginal

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open MiddleSource RenamedMemory

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000

theorem run_original2 (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ original_chunk2_ports → n ≤ sourceBounds original2Names limits r)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_1 : MemoryAs s "vto_copy_1" 256 (fun i => bf one16))
    (mem_vto_copy_2 : MemoryAs s "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) limits
      ((Kernels.original.surfaceBody.drop 99).take 57) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk2_writes.map original2Names.regions → t.mem r i = s.mem r i := by
  let seed := relabel original2Names.symm s
  obtain ⟨u, ⟨ran, data⟩, frame⟩ := original_chunk2_with_frame rest
    (sourceBounds original2Names limits) fit seed
    mem_input0 mem_vmasked_fill mem_vto_copy mem_vto_copy_1 mem_vto_copy_2 mem_vto_copy_3 mem_vto_copy_4 mem_vto_copy_5 mem_vto_copy_6
  have checked := original2_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel original2Names u, ⟨⟨checked.1, checked.2⟩, data⟩, relabel_frame frame⟩

#axiomsClean run_original2


theorem run_original3 (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ original_chunk3_ports → n ≤ sourceBounds original3Names limits r)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) limits
      ((Kernels.original.surfaceBody.drop 156).take 57) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk3_writes.map original3Names.regions → t.mem r i = s.mem r i := by
  let seed := relabel original3Names.symm s
  obtain ⟨u, ⟨ran, data⟩, frame⟩ := original_chunk3_with_frame rest
    (sourceBounds original3Names limits) fit seed
    mem_input0 mem_vmasked_fill mem_vmm_1 mem_vto_copy_3 mem_vto_copy_4 mem_vto_copy_5 mem_vto_copy_6
  have checked := original3_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel original3Names u, ⟨⟨checked.1, checked.2⟩, data⟩, relabel_frame frame⟩

#axiomsClean run_original3


private theorem identity_vmasked_fill : original4Names.regions "vmasked_fill" = "vmasked_fill" := rfl
private theorem identity_vmm_1 : original4Names.regions "vmm_1" = "vmm_1" := rfl
private theorem identity_vmm_2 : original4Names.regions "vmm_2" = "vmm_2" := rfl
private theorem identity_vmm_3 : original4Names.regions "vmm_3" = "vmm_3" := rfl
private theorem identity_vto_copy_6 : original4Names.regions "vto_copy_6" = "vto_copy_6" := rfl
private theorem identity_vcat : original4Names.regions "vcat" = "vcat" := rfl
private theorem identity_vcat_1 : original4Names.regions "vcat_1" = "vcat_1" := rfl

attribute [local irreducible] original4Names original38 original39 original40 original41 original42 original43 original44 original45 original46 original47 original48 original49 original50 original51 in
theorem run_original4 (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ sourceBounds original4Names limits r)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) limits
      ((Kernels.original.surfaceBody.drop 213).take 70) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes.map original4Names.regions → t.mem r i = s.mem r i := by
  let seed := relabel original4Names.symm s
  obtain ⟨u, ⟨ran, cat, key, mask, query, value, output⟩, frame⟩ := original_chunk4_with_frame rest
    (sourceBounds original4Names limits) fit seed
    (source_memory identity_vmasked_fill mem_vmasked_fill) (source_memory identity_vmm_1 mem_vmm_1)
    (source_memory identity_vmm_2 mem_vmm_2) (source_memory identity_vmm_3 mem_vmm_3)
    (source_memory identity_vto_copy_6 mem_vto_copy_6)
  have checked := original4_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  exact ⟨relabel original4Names u, ⟨⟨checked.1, checked.2⟩, target_memory identity_vcat cat, target_memory identity_vcat_1 key,
    target_memory identity_vmasked_fill mask, target_memory identity_vmm_1 query,
    target_memory identity_vmm_3 value, target_memory identity_vto_copy_6 output⟩, relabel_frame frame⟩

#axiomsClean run_original4


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MiddleOriginal
