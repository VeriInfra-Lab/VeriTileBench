import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk1

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

structure Inputs (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  queryGamma : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  queryHeads : MemoryAs s "parameter2" 393216 (fun i => fp (queryHeads i))
  keyProjection : MemoryAs s "parameter3" 163840 (fun i => fp (keyProjection i))
  keyGamma : MemoryAs s "parameter4" 256 (fun _ => fp zero32)
  keyHeads : MemoryAs s "parameter5" 524288 (fun i => fp (keyHeads i))
  outputWeights : MemoryAs s "parameter6" 524288 (fun _ => fp zero32)
  sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)

private def region (side name : String) : RegionName := ⟨side ++ name⟩

structure Projected (side : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s (region side "vto_copy") 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGamma : MemoryAs s (region side "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region side "vto_copy_2") 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s (region side "vto_copy_3") 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGamma : MemoryAs s (region side "vto_copy_4") 256 (fun _ => bf one16)
  keyHeads : MemoryAs s (region side "vto_copy_5") 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeights : MemoryAs s (region side "vto_copy_6") 524288 (fun _ => bf plus16)

private theorem projection_capacity : ProjectionFits bounds := by
  have fit : projectionPorts.all (fun p => decide (p.2 ≤ bounds p.1)) = Bool.true := by
    decide +kernel
  intro name size member
  exact of_decide_eq_true (List.all_eq_true.mp fit (name, size) member)

private theorem bind_trace {M : Algebra Word} {s t : State Word} {body source : List ComputeStmt}
    (trace : Trace M bounds body s t) (binding : body = source) : Trace M bounds source s t :=
  Eq.mp (congrArg (fun code => Trace M bounds code s t) binding) trace

private abbrev primitive (rest : Algebra Word) := projectionRest (literalRest rest)
private abbrev sinkModel := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model

private theorem original_first_source :
    (original0.surfaceBody ++
      original1.surfaceBody ++
      original2.surfaceBody ++
      original3.surfaceBody ++
      original4.surfaceBody ++
      original5.surfaceBody ++
      original6.surfaceBody ++
      original7.surfaceBody ++
      original8.surfaceBody ++
      original9.surfaceBody) = Kernels.original.surfaceBody.take 50 := rfl

private theorem original_second_source :
    (original10.surfaceBody ++
      original11.surfaceBody ++
      original12.surfaceBody ++
      original13.surfaceBody ++
      original14.surfaceBody ++
      original15.surfaceBody) = (Kernels.original.surfaceBody.drop 50).take 30 := rfl

theorem original_projection (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (sinkModel rest) bounds (Kernels.original.surfaceBody.take 80) s t ∧
      Projected "" t ∧ MemoryAs t "parameter7" 8 (fun _ => fp negativeInfinity) := by
  obtain ⟨first, ranFirst, tokens0, qGain, kGain, qHead, kProject, kHead, outWeights, qProject, keptFirst⟩ :=
    original_projection_chunk0 (primitive rest) bounds projection_capacity s
      inputs.tokens inputs.queryProjection inputs.queryGamma inputs.queryHeads inputs.keyProjection
      inputs.keyGamma inputs.keyHeads inputs.outputWeights
  obtain ⟨t, ranNext, tokens1, queryProjection, queryGamma, queryHeads, keyProjection, keyGamma, keyHeads, outputWeights, keptNext⟩ :=
    original_projection_chunk1 (primitive rest) bounds projection_capacity first tokens0 qGain kGain qHead kProject kHead outWeights qProject
  have actualFirst := bind_trace ranFirst original_first_source
  have actualNext := bind_trace ranNext original_second_source
  have binding : Kernels.original.surfaceBody.take 50 ++ (Kernels.original.surfaceBody.drop 50).take 30 =
      Kernels.original.surfaceBody.take 80 := rfl
  have out := bind_trace (actualFirst.concat actualNext) binding
  refine ⟨t, ?_, ⟨tokens1, queryProjection, queryGamma, queryHeads, keyProjection,
    keyGamma, keyHeads, outputWeights⟩, ?_⟩
  · change Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model rest) bounds _ s t
    rw [SinkSource.base_model]
    exact out
  · intro i inside
    rw [keptNext i, keptFirst i]
    exact inputs.sink i inside

#axiomsClean original_projection

private theorem candidate_first_source :
    (candidate0.surfaceBody ++
      candidate1.surfaceBody ++
      candidate2.surfaceBody ++
      candidate3.surfaceBody ++
      candidate4.surfaceBody ++
      candidate5.surfaceBody ++
      candidate6.surfaceBody ++
      candidate7.surfaceBody ++
      candidate8.surfaceBody ++
      candidate9.surfaceBody) = Kernels.candidate.surfaceBody.take 50 := rfl

private theorem candidate_second_source :
    (candidate10.surfaceBody ++
      candidate11.surfaceBody ++
      candidate12.surfaceBody ++
      candidate13.surfaceBody ++
      candidate14.surfaceBody ++
      candidate15.surfaceBody) = (Kernels.candidate.surfaceBody.drop 50).take 30 := rfl

theorem candidate_projection (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (sinkModel rest) bounds (Kernels.candidate.surfaceBody.take 80) s t ∧
      Projected "candidate_" t ∧ MemoryAs t "parameter7" 8 (fun _ => fp negativeInfinity) := by
  obtain ⟨first, ranFirst, qGain, kGain, qHead, kProject, kHead, outWeights, qProject, tokens0, keptFirst⟩ :=
    candidate_projection_chunk0 (primitive rest) bounds projection_capacity s
      inputs.tokens inputs.queryProjection inputs.queryGamma inputs.queryHeads inputs.keyProjection
      inputs.keyGamma inputs.keyHeads inputs.outputWeights
  obtain ⟨t, ranNext, queryProjection, queryGamma, queryHeads, keyProjection, keyGamma, keyHeads, outputWeights, tokens1, keptNext⟩ :=
    candidate_projection_chunk1 (primitive rest) bounds projection_capacity first qGain kGain qHead kProject kHead outWeights qProject tokens0
  have actualFirst := bind_trace ranFirst candidate_first_source
  have actualNext := bind_trace ranNext candidate_second_source
  have binding : Kernels.candidate.surfaceBody.take 50 ++ (Kernels.candidate.surfaceBody.drop 50).take 30 =
      Kernels.candidate.surfaceBody.take 80 := rfl
  have out := bind_trace (actualFirst.concat actualNext) binding
  refine ⟨t, ?_, ⟨tokens1, queryProjection, queryGamma, queryHeads, keyProjection,
    keyGamma, keyHeads, outputWeights⟩, ?_⟩
  · change Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model rest) bounds _ s t
    rw [SinkSource.base_model]
    exact out
  · intro i inside
    rw [keptNext i, keptFirst i]
    exact inputs.sink i inside

#axiomsClean candidate_projection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix
