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

attribute [local irreducible] RotaryStages.QueryEvenSumProduct.run in
theorem execute_stage0 (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vmm_1") 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryEvenSumProduct.code (stage0_layout layout) 65536).surfaceBody s t ∧
      MemoryAs t (layout.region "vmul_14") 65536 (fun _ => bf plus16) ∧
      Frames [(layout.region "vmul_14",65536)] s t := by
  let stageModel := witnessRest (SinkPreparation.literalRest rest)
  have fit (r : RegionName) (n : Nat) (listed : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) listed)
  let step0 := RotaryStages.QueryEvenSumProduct.run (stage0_layout layout) stageModel 65536 s
  have trace0 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryEvenSumProduct.code (stage0_layout layout) 65536).surfaceBody s step0.val := by
    constructor
    · exact step0.property
    · exact RotaryStages.QueryEvenSumProduct.safe (stage0_layout layout) stageModel 65536 s bounds
        (fit (layout.region "vmm_1") 524288 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vmul_14") 65536 (by simp [capacity,writes]))
  have frame0 : Frames [((layout.region "vmul_14"), 65536)] s step0.val :=
    one_write (RotaryStages.QueryEvenSumProduct.frame (stage0_layout layout) stageModel 65536 s)
  have words : MemoryAs step0.val (layout.region "vmul_14") 65536 (fun _ => bf plus16) :=
    RotaryStages.QueryEvenSumProduct.words (stage0_layout layout) stageModel 65536 s (Nat.le_refl _) input0
  exact attach_stage (layout.region "vmul_14") 65536 trace0 words frame0

#axiomsClean execute_stage0
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
