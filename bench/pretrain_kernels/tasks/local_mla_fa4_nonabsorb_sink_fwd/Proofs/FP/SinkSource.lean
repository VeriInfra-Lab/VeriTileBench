import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkPreparationTrace

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
  (scale narrow trace_and_readback model literalRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

theorem original_source :
    (Kernels.original.surfaceBody.drop 80).take 10 =
      (scale 8 "vmul_7").surfaceBody ++ (narrow 8 "vmul_7" "vto_copy_14").surfaceBody := rfl

theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 80).take 10 =
      (scale 8 "candidate_vmul_7").surfaceBody ++
        (narrow 8 "candidate_vmul_7" "candidate_vto_copy_14").surfaceBody := rfl

theorem base_model (rest : Algebra Word) :
    model rest = VeriTile.Triton.FP.NonAbsorbWideScore.model
      (VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest (projectionRest (literalRest rest))) := rfl

theorem original_trace (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 8 ≤ b "parameter7") (scratch : 8 ≤ b "vmul_7") (store : 8 ≤ b "vto_copy_14")
    (input : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    ∃ t, Trace (model rest) b ((Kernels.original.surfaceBody.drop 80).take 10) s t ∧
      (∀ i < 8, t.mem "vto_copy_14" i = Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))) ∧
      ∀ (r : RegionName) i, r ≠ "vmul_7" → r ≠ "vto_copy_14" → t.mem r i = s.mem r i := by
  obtain ⟨t, trace, word, frame⟩ :=
    trace_and_readback rest b "vmul_7" "vto_copy_14" s read scratch store input
  exact ⟨t, Eq.mp (congrArg (fun code => Trace (model rest) b code s t) original_source.symm) trace, word, frame⟩

theorem candidate_trace (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (read : 8 ≤ b "parameter7") (scratch : 8 ≤ b "candidate_vmul_7") (store : 8 ≤ b "candidate_vto_copy_14")
    (input : ∀ i < 8, s.mem "parameter7" i = Cell.mk .real (store32 negativeInfinity)) :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 80).take 10) s t ∧
      (∀ i < 8, t.mem "candidate_vto_copy_14" i = Cell.mk .bf16 (store16 (FP.Value.infinity .bf16 Bool.true))) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmul_7" → r ≠ "candidate_vto_copy_14" → t.mem r i = s.mem r i := by
  obtain ⟨t, trace, word, frame⟩ :=
    trace_and_readback rest b "candidate_vmul_7" "candidate_vto_copy_14" s read scratch store input
  exact ⟨t, Eq.mp (congrArg (fun code => Trace (model rest) b code s t) candidate_source.symm) trace, word, frame⟩

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean base_model
#axiomsClean original_trace
#axiomsClean candidate_trace

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkSource
