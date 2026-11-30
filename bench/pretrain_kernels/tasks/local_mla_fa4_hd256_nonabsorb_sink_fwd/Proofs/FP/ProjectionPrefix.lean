import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalProjectionCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.PrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkPreparationTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds


namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen16 one16 queryWord keyWord)
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.StaticRegionFrame (run_preserves)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000

structure Input (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  queryBias : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  queryHeads : MemoryAs s "parameter2" 524288 (fun i => fp (queryHeads i))
  keyProjection : MemoryAs s "parameter3" 163840 (fun i => fp (keyProjection i))
  keyBias : MemoryAs s "parameter4" 256 (fun _ => fp zero32)
  keyHeads : MemoryAs s "parameter5" 917504 (fun i => fp (keyHeads i))
  outputWeights : MemoryAs s "parameter6" 1048576 (fun _ => fp zero32)
  sinkLogits : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)

private def region (scratchPrefix name : String) : RegionName := ⟨scratchPrefix ++ name⟩

structure Prepared (scratchPrefix : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeights : MemoryAs s (region scratchPrefix "vto_copy") 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryNorm : MemoryAs s (region scratchPrefix "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region scratchPrefix "vto_copy_2") 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeights : MemoryAs s (region scratchPrefix "vto_copy_3") 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyNorm : MemoryAs s (region scratchPrefix "vto_copy_4") 256 (fun _ => bf one16)
  keyHeads : MemoryAs s (region scratchPrefix "vto_copy_5") 917504
    (fun i => bf (if i / 256 % 448 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeights : MemoryAs s (region scratchPrefix "vto_copy_6") 1048576 (fun _ => bf plus16)
  sinkLogits : ∀ i < 8, s.mem (region scratchPrefix "vto_copy_14") i =
    Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))

abbrev bounds := WitnessInput.bounds

private theorem original_ports :
    (originalProjectionPorts ++ originalCastPorts).all
      (fun port => decide (port.2 ≤ bounds port.1)) = Bool.true := by decide +kernel

private theorem original_prefix_parts :
    Kernels.original.surfaceBody.take 80 =
      (original0.surfaceBody ++ (original1.surfaceBody ++ (original2.surfaceBody ++ (original3.surfaceBody ++ (original4.surfaceBody ++ (original5.surfaceBody ++ (original6.surfaceBody ++ (original7.surfaceBody ++ (original8.surfaceBody ++ (original9.surfaceBody)))))))))) ++
      (original10.surfaceBody ++ (original11.surfaceBody ++ (original12.surfaceBody ++ (original13.surfaceBody ++ (original14.surfaceBody ++ (original15.surfaceBody)))))) := by
  rw [SourcePrefix.original_prefix]
  rfl

theorem original_prepares (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 90) s t ∧
      Prepared "" t := by
  let primitive := SinkPreparation.literalRest rest
  have projectFits (r : RegionName) (n : Nat) (present : (r,n) ∈ originalProjectionPorts) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp original_ports (r,n) (List.mem_append_left _ present))
  have castFits (r : RegionName) (n : Nat) (present : (r,n) ∈ originalCastPorts) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp original_ports (r,n) (List.mem_append_right _ present))
  obtain ⟨s0,first,in0,bias0,bias1,m2,m3,m5,m6,a0⟩ := original_projection_prefix primitive bounds projectFits s
    input.tokens input.queryProjection input.queryBias input.queryHeads input.keyProjection
    input.keyBias input.keyHeads input.outputWeights
  obtain ⟨s1,casts,input0,v0,v1,v2,v3,v4,v5,v6⟩ := original_casts primitive bounds castFits s0 in0 bias0 bias1 m2 m3 m5 m6 a0
  have prefixTrace : Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 80) s s1 := by
    rw [original_prefix_parts]
    exact first.concat casts
  have sinkInput (i : Nat) (inside : i < 8) :
      s1.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity) :=
    (run_preserves (SinkPreparation.model rest) original_prefix_avoids prefixTrace.1 i).trans
      (input.sinkLogits i inside)
  obtain ⟨t,sinkTrace,sinkWords,frame⟩ := SinkPreparation.original_trace rest bounds s1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sinkInput
  refine ⟨t,?_,?_,?_,?_,?_,?_,?_,?_,?_,sinkWords⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take (80 + 10)) s t
    rw [List.take_add]
    exact prefixTrace.concat sinkTrace
  · intro i bound
    exact (frame "input0" i (by decide) (by decide)).trans (input0 i bound)
  · intro i bound
    exact (frame "vto_copy" i (by decide) (by decide)).trans (v0 i bound)
  · intro i bound
    exact (frame "vto_copy_1" i (by decide) (by decide)).trans (v1 i bound)
  · intro i bound
    exact (frame "vto_copy_2" i (by decide) (by decide)).trans (v2 i bound)
  · intro i bound
    exact (frame "vto_copy_3" i (by decide) (by decide)).trans (v3 i bound)
  · intro i bound
    exact (frame "vto_copy_4" i (by decide) (by decide)).trans (v4 i bound)
  · intro i bound
    exact (frame "vto_copy_5" i (by decide) (by decide)).trans (v5 i bound)
  · intro i bound
    exact (frame "vto_copy_6" i (by decide) (by decide)).trans (v6 i bound)

#axiomsClean original_prepares

private theorem candidate_ports :
    (candidateProjectionPorts ++ candidateCastPorts).all
      (fun port => decide (port.2 ≤ bounds port.1)) = Bool.true := by decide +kernel

private theorem candidate_prefix_parts :
    Kernels.candidate.surfaceBody.take 80 =
      (candidate0.surfaceBody ++ (candidate1.surfaceBody ++ (candidate2.surfaceBody ++ (candidate3.surfaceBody ++ (candidate4.surfaceBody ++ (candidate5.surfaceBody ++ (candidate6.surfaceBody ++ (candidate7.surfaceBody ++ (candidate8.surfaceBody ++ (candidate9.surfaceBody)))))))))) ++
      (candidate10.surfaceBody ++ (candidate11.surfaceBody ++ (candidate12.surfaceBody ++ (candidate13.surfaceBody ++ (candidate14.surfaceBody ++ (candidate15.surfaceBody)))))) := by
  rw [SourcePrefix.candidate_prefix]
  rfl

theorem candidate_prepares (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 90) s t ∧
      Prepared "candidate_" t := by
  let primitive := SinkPreparation.literalRest rest
  have projectFits (r : RegionName) (n : Nat) (present : (r,n) ∈ candidateProjectionPorts) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp candidate_ports (r,n) (List.mem_append_left _ present))
  have castFits (r : RegionName) (n : Nat) (present : (r,n) ∈ candidateCastPorts) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp candidate_ports (r,n) (List.mem_append_right _ present))
  obtain ⟨s0,first,bias0,bias1,m2,m3,m5,m6,a0,in0⟩ := candidate_projection_prefix primitive bounds projectFits s
    input.tokens input.queryProjection input.queryBias input.queryHeads input.keyProjection
    input.keyBias input.keyHeads input.outputWeights
  obtain ⟨s1,casts,v0,v1,v2,v3,v4,v5,v6,input0⟩ := candidate_chunk1 primitive bounds castFits s0 bias0 bias1 m2 m3 m5 m6 a0 in0
  have prefixTrace : Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 80) s s1 := by
    rw [candidate_prefix_parts]
    exact first.concat casts
  have sinkInput (i : Nat) (inside : i < 8) :
      s1.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity) :=
    (run_preserves (SinkPreparation.model rest) candidate_prefix_avoids prefixTrace.1 i).trans
      (input.sinkLogits i inside)
  obtain ⟨t,sinkTrace,sinkWords,frame⟩ := SinkPreparation.candidate_trace rest bounds s1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sinkInput
  refine ⟨t,?_,?_,?_,?_,?_,?_,?_,?_,?_,sinkWords⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take (80 + 10)) s t
    rw [List.take_add]
    exact prefixTrace.concat sinkTrace
  · intro i bound
    exact (frame "input0" i (by decide) (by decide)).trans (input0 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy" i (by decide) (by decide)).trans (v0 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_1" i (by decide) (by decide)).trans (v1 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_2" i (by decide) (by decide)).trans (v2 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_3" i (by decide) (by decide)).trans (v3 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_4" i (by decide) (by decide)).trans (v4 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_5" i (by decide) (by decide)).trans (v5 i bound)
  · intro i bound
    exact (frame "candidate_vto_copy_6" i (by decide) (by decide)).trans (v6 i bound)

#axiomsClean candidate_prepares

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix
