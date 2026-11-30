import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationStage0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationStage1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationStage2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationStage3

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000

theorem execute (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vmm_1") 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0)))))
    (input1 : MemoryAs s (layout.region "vsub") 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (code layout) s t ∧
      MemoryAs t (layout.region "vcat") 131072 (fun _ => bf plus16) ∧ Frames (writes layout) s t := by
  obtain ⟨s0,trace0,words0,frame0⟩ :=
    execute_stage0 layout rest s fits input0
  have source1_0 := retain_words frame0
    (by simp [Layout.region,String.append_right_inj]) input0
  obtain ⟨s1,trace1,words1,frame1⟩ :=
    execute_stage1 layout rest s0 fits source1_0
  have source2_0 := retain_words frame1
    (by simp [Layout.region,String.append_right_inj]) words0
  obtain ⟨s2,trace2,words2,frame2⟩ :=
    execute_stage2 layout rest s1 fits source2_0 words1
  have source3_0 := retain_words ((frame0.append frame1).append frame2)
    (by simp [Layout.region,String.append_right_inj]) input1
  obtain ⟨s3,trace3,words3,frame3⟩ :=
    execute_stage3 layout rest s2 fits source3_0 words2
  exact ⟨s3, trace0.concat (trace1.concat (trace2.concat trace3)), words3,
    frame0.append (frame1.append (frame2.append frame3))⟩

#axiomsClean execute

theorem original_source :
    (Kernels.original.surfaceBody.drop 228).take 20 =
      code originalLayout := rfl

#axiomsClean original_source

theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 211).take 20 =
      code candidateLayout := rfl

#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
