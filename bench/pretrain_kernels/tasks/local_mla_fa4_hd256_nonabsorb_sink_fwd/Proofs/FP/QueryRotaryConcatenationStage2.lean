import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenationLayout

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

attribute [local irreducible] RotaryStages.QuerySum.run in
theorem execute_stage2 (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vmul_14") 65536 (fun _ => bf plus16))
    (input1 : MemoryAs s (layout.region "vmul_15") 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QuerySum.code (stage2_layout layout) 65536).surfaceBody s t ∧
      MemoryAs t (layout.region "vadd_4") 65536 (fun _ => bf plus16) ∧
      Frames [(layout.region "vadd_4",65536)] s t := by
  let stageModel := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest stageModel
  have fit (r : RegionName) (n : Nat) (listed : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) listed)
  let step2 := RotaryStages.QuerySum.run (stage2_layout layout) primitive 65536 s
  have trace2 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QuerySum.code (stage2_layout layout) 65536).surfaceBody s step2.val := by
    constructor
    · exact step2.property
    · exact RotaryStages.QuerySum.safe (stage2_layout layout) primitive 65536 s bounds
        (fit (layout.region "vmul_14") 65536 (by simp [capacity,writes])) (fit (layout.region "vmul_15") 65536 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vadd_4") 65536 (by simp [capacity,writes]))
  have frame2 : Frames [((layout.region "vadd_4"), 65536)] s step2.val :=
    one_write (RotaryStages.QuerySum.frame (stage2_layout layout) primitive 65536 s)
  have words : MemoryAs step2.val (layout.region "vadd_4") 65536 (fun _ => bf plus16) :=
    RotaryStages.QuerySum.words (stage2_layout layout) primitive 65536 s (Nat.le_refl _) input0 input1
  exact attach_stage (layout.region "vadd_4") 65536 trace2 words frame2

#axiomsClean execute_stage2
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
