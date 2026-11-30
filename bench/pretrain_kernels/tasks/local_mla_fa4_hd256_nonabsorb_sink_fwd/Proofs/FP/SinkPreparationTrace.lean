import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000

attribute [local irreducible] runScale runNarrow

theorem trace_and_readback (rest : Algebra Word) (b : RegionName → Nat)
    (scratch output : RegionName) (s : State Word)
    (inputBound : 8 ≤ b "parameter7") (scratchBound : 8 ≤ b scratch) (outputBound : 8 ≤ b output)
    (input : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    ∃ t, Trace (model rest) b
      ((scale 8 scratch).surfaceBody ++ (narrow 8 scratch output).surfaceBody) s t ∧
      (∀ i < 8, t.mem output i = Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))) ∧
      ∀ (r : RegionName) i, r ≠ scratch → r ≠ output → t.mem r i = s.mem r i := by
  let scaled := runScale (model rest) 8 scratch s
  let narrowed := runNarrow (model rest) 8 scratch output scaled.val
  have first : Trace (model rest) b (scale 8 scratch).surfaceBody s scaled.val :=
    ⟨scaled.property, scale_safe (model rest) 8 scratch s b inputBound scratchBound⟩
  have second : Trace (model rest) b (narrow 8 scratch output).surfaceBody scaled.val narrowed.val :=
    ⟨narrowed.property, narrow_safe (model rest) 8 scratch output scaled.val b scratchBound outputBound⟩
  refine ⟨narrowed.val, first.concat second, ?_, ?_⟩
  · intro i inside
    exact prepared_sink rest 8 scratch output s i inside (input i inside)
  · intro r i outsideScale outsideOutput
    exact (narrow_frame (model rest) 8 scratch output scaled.val r i (Or.inl outsideOutput)).trans
      (scale_frame (model rest) 8 scratch s r i (Or.inl outsideScale))

theorem original_trace (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputBound : 8 ≤ b "parameter7") (scratchBound : 8 ≤ b "vmul_7")
    (outputBound : 8 ≤ b "vto_copy_14")
    (input : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    ∃ t, Trace (model rest) b ((Kernels.original.surfaceBody.drop 80).take 10) s t ∧
      (∀ i < 8, t.mem "vto_copy_14" i = Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))) ∧
      ∀ (r : RegionName) i, r ≠ "vmul_7" → r ≠ "vto_copy_14" → t.mem r i = s.mem r i := by
  obtain ⟨t, h, readback, frame⟩ :=
    trace_and_readback rest b "vmul_7" "vto_copy_14" s inputBound scratchBound outputBound input
  have run := Eq.mp (congrArg (fun code => Trace (model rest) b code s t) original_source.symm) h
  exact ⟨t, run, readback, frame⟩

theorem candidate_trace (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputBound : 8 ≤ b "parameter7") (scratchBound : 8 ≤ b "candidate_vmul_7")
    (outputBound : 8 ≤ b "candidate_vto_copy_14")
    (input : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 80).take 10) s t ∧
      (∀ i < 8, t.mem "candidate_vto_copy_14" i = Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmul_7" → r ≠ "candidate_vto_copy_14" → t.mem r i = s.mem r i := by
  obtain ⟨t, h, readback, frame⟩ :=
    trace_and_readback rest b "candidate_vmul_7" "candidate_vto_copy_14" s inputBound scratchBound outputBound input
  have run := Eq.mp (congrArg (fun code => Trace (model rest) b code s t) candidate_source.symm) h
  exact ⟨t, run, readback, frame⟩

#axiomsClean original_trace
#axiomsClean candidate_trace

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
