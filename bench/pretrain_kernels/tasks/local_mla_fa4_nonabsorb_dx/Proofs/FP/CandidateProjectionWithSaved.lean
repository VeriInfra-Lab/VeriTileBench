import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateProjectionReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleCandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProjectionWithSaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd local_mla_fa4_nonabsorb_sink_fwd.MiddleSource local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000

theorem run_candidate2 (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk2_ports → n ≤ sourceBounds candidate2Names limits r)
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_1 : MemoryAs s "candidate_vto_copy_1" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_2 : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, (Trace (model (witnessRest rest)) limits
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 90).take 57) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a))) ∧
      MemoryAs t (candidate2Names.regions "candidate_vto_copy_16") 65536 (fun _ => fp sixteen32) ∧
      MemoryAs t (candidate2Names.regions "candidate_vrsqrt") 256 (fun _ => fp inverse16)∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk2_writes.map candidate2Names.regions → t.mem r i = s.mem r i := by
  let seed := relabel candidate2Names.symm s
  obtain ⟨u, ⟨ran, data⟩, frame⟩ := candidate_chunk2_with_frame rest
    (sourceBounds candidate2Names limits) fit seed
    mem_candidate_vto_copy mem_candidate_vto_copy_1 mem_candidate_vto_copy_2 mem_candidate_vto_copy_3 mem_candidate_vto_copy_4 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6 mem_input0
  have checked := candidate2_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  obtain ⟨raw, inverse⟩ := CandidateProjectionReadback.query_saved rest
    (sourceBounds candidate2Names limits) fit seed u mem_input0 mem_candidate_vto_copy ran
  exact ⟨relabel candidate2Names u, ⟨⟨checked.1, checked.2⟩, data⟩,
    target_memory (names := candidate2Names) rfl raw,
    target_memory (names := candidate2Names) rfl inverse, relabel_frame frame⟩

#axiomsClean run_candidate2


theorem run_candidate3 (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk3_ports → n ≤ sourceBounds candidate3Names limits r)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, (Trace (model (witnessRest rest)) limits
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 147).take 49) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_21" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16)) ∧
      MemoryAs t (candidate3Names.regions "candidate_vto_copy_18") 65536 (fun _ => fp sixteen32) ∧
      MemoryAs t (candidate3Names.regions "candidate_vrsqrt_1") 256 (fun _ => fp inverse16)∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk3_writes.map candidate3Names.regions → t.mem r i = s.mem r i := by
  let seed := relabel candidate3Names.symm s
  obtain ⟨u, ⟨ran, data⟩, frame⟩ := candidate_chunk3_with_frame rest
    (sourceBounds candidate3Names limits) fit seed
    mem_candidate_vmm_1 mem_candidate_vto_copy_3 mem_candidate_vto_copy_4 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6 mem_input0
  have checked := candidate3_source.transfer (model (witnessRest rest)) limits s u ran.ran ran.safe
  obtain ⟨raw, inverse⟩ := CandidateProjectionReadback.key_saved rest
    (sourceBounds candidate3Names limits) fit seed u mem_input0 mem_candidate_vto_copy_3 ran
  exact ⟨relabel candidate3Names u, ⟨⟨checked.1, checked.2⟩, data⟩,
    target_memory (names := candidate3Names) rfl raw,
    target_memory (names := candidate3Names) rfl inverse, relabel_frame frame⟩

#axiomsClean run_candidate3


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProjectionWithSaved
