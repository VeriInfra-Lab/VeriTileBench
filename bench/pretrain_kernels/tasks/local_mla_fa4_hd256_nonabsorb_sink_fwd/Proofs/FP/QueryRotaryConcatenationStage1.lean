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

attribute [local irreducible] RotaryStages.QueryOddSumProduct.run in
theorem execute_stage1 (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vmm_1") 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryOddSumProduct.code (stage1_layout layout) 65536).surfaceBody s t ∧
      MemoryAs t (layout.region "vmul_15") 65536 (fun _ => bf plus16) ∧
      Frames [(layout.region "vmul_15",65536)] s t := by
  let stageModel := witnessRest (SinkPreparation.literalRest rest)
  have fit (r : RegionName) (n : Nat) (listed : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) listed)
  let step1 := RotaryStages.QueryOddSumProduct.run (stage1_layout layout) stageModel 65536 s
  have trace1 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryOddSumProduct.code (stage1_layout layout) 65536).surfaceBody s step1.val := by
    constructor
    · exact step1.property
    · exact RotaryStages.QueryOddSumProduct.safe (stage1_layout layout) stageModel 65536 s bounds
        (fit (layout.region "vmm_1") 524288 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vmul_15") 65536 (by simp [capacity,writes]))
  have frame1 : Frames [((layout.region "vmul_15"), 65536)] s step1.val :=
    one_write (RotaryStages.QueryOddSumProduct.frame (stage1_layout layout) stageModel 65536 s)
  have words : MemoryAs step1.val (layout.region "vmul_15") 65536 (fun _ => bf plus16) :=
    RotaryStages.QueryOddSumProduct.words (stage1_layout layout) stageModel 65536 s (Nat.le_refl _) input0
  exact attach_stage (layout.region "vmul_15") 65536 trace1 words frame1

#axiomsClean execute_stage1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
