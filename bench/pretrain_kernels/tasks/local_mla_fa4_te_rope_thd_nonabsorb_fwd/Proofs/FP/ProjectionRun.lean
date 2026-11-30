import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

private abbrev bounds := BufferBounds.bounds
private abbrev port (stem name : String) : RegionName := ⟨stem ++ name⟩

structure Inputs (s : State Word) : Prop where
  input : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  queryGain : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  queryHeads : MemoryAs s "parameter2" 393216 (fun i => fp (queryHeads i))
  keyProjection : MemoryAs s "parameter3" 163840 (fun i => fp (keyProjection i))
  keyGain : MemoryAs s "parameter4" 256 (fun _ => fp zero32)
  keyHeads : MemoryAs s "parameter5" 524288 (fun i => fp (keyHeads i))
  outputWeight : MemoryAs s "parameter6" 524288 (fun _ => fp zero32)

structure Prepared (stem : String) (s : State Word) : Prop where
  input : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s (port stem "vto_copy") 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (port stem "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (port stem "vto_copy_2") 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s (port stem "vto_copy_3") 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (port stem "vto_copy_4") 256 (fun _ => bf one16)
  keyHeads : MemoryAs s (port stem "vto_copy_5") 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeight : MemoryAs s (port stem "vto_copy_6") 524288 (fun _ => bf plus16)

private theorem fits : ProjectionFits bounds := by
  intro r n listed
  have allFit : projectionPorts.all (fun pair => decide (pair.2 ≤ bounds pair.1)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFit (r, n) listed)

private theorem reference_source (shifted : Bool) :
    (original0.surfaceBody ++
      original1.surfaceBody ++
      original2.surfaceBody ++
      original3.surfaceBody ++
      original4.surfaceBody ++
      original5.surfaceBody ++
      original6.surfaceBody ++
      original7.surfaceBody ++
      original8.surfaceBody ++
      original9.surfaceBody) ++ (original10.surfaceBody ++
      original11.surfaceBody ++
      original12.surfaceBody ++
      original13.surfaceBody ++
      original14.surfaceBody ++
      original15.surfaceBody) =
      (SourceLayout.referenceBody shifted).take 80 := by
  cases shifted <;> rfl

private theorem candidate_source (shifted : Bool) :
    (candidate0.surfaceBody ++
      candidate1.surfaceBody ++
      candidate2.surfaceBody ++
      candidate3.surfaceBody ++
      candidate4.surfaceBody ++
      candidate5.surfaceBody ++
      candidate6.surfaceBody ++
      candidate7.surfaceBody ++
      candidate8.surfaceBody ++
      candidate9.surfaceBody) ++ (candidate10.surfaceBody ++
      candidate11.surfaceBody ++
      candidate12.surfaceBody ++
      candidate13.surfaceBody ++
      candidate14.surfaceBody ++
      candidate15.surfaceBody) =
      (SourceLayout.candidateBody shifted).take 80 := by
  cases shifted <;> rfl

theorem reference (rest : Algebra Word) (shifted : Bool) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) bounds (SourceLayout.referenceBody shifted |>.take 80) s t ∧
      Prepared "" t := by
  obtain ⟨a, first, tokens, qGain, kGain, qHead, kWeight, kHead, output, qWeight, _⟩ :=
    original_projection_chunk0 rest bounds fits s input.input input.queryProjection input.queryGain
      input.queryHeads input.keyProjection input.keyGain input.keyHeads input.outputWeight
  obtain ⟨t, last, data, q, gq, qh, k, gk, kh, w, _⟩ :=
    original_projection_chunk1 rest bounds fits a tokens qGain kGain qHead kWeight kHead output qWeight
  exact ⟨t, pin (first.concat last) (reference_source shifted), ⟨data, q, gq, qh, k, gk, kh, w⟩⟩

theorem candidate (rest : Algebra Word) (shifted : Bool) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) bounds (SourceLayout.candidateBody shifted |>.take 80) s t ∧
      Prepared "candidate_" t := by
  obtain ⟨a, first, qGain, kGain, qHead, kWeight, kHead, output, qWeight, tokens, _⟩ :=
    candidate_projection_chunk0 rest bounds fits s input.input input.queryProjection input.queryGain
      input.queryHeads input.keyProjection input.keyGain input.keyHeads input.outputWeight
  obtain ⟨t, last, q, gq, qh, k, gk, kh, w, data, _⟩ :=
    candidate_projection_chunk1 rest bounds fits a qGain kGain qHead kWeight kHead output qWeight tokens
  exact ⟨t, pin (first.concat last) (candidate_source shifted), ⟨data, q, gq, qh, k, gk, kh, w⟩⟩

#axiomsClean fits
#axiomsClean reference_source
#axiomsClean candidate_source
#axiomsClean reference
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun
