import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyRotaryConcatenationLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.KeyConcatenation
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

attribute [local irreducible] RotaryStages.KeyConcat.run in
private theorem execute_stage3_at (width : Nat) (fitsWidth : width ≤ 16384)
    (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vsub_1") 8192 (fun _ => bf plus16))
    (input1 : MemoryAs s (layout.region "vadd_5") 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      (RotaryStages.KeyConcat.code (stage3_layout layout) width).surfaceBody s t ∧
      MemoryAs t (layout.region "vcat_1") width (fun _ => bf plus16) ∧
      Frames [(layout.region "vcat_1",width)] s t := by
  let stageModel := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest stageModel
  have fit (r : RegionName) (n : Nat) (listed : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) listed)
  let step3 := RotaryStages.KeyConcat.run (stage3_layout layout) primitive width s
  have trace3 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.KeyConcat.code (stage3_layout layout) width).surfaceBody s step3.val := by
    constructor
    · exact step3.property
    · exact RotaryStages.KeyConcat.safe (stage3_layout layout) primitive width s bounds
        (fit (layout.region "vsub_1") 8192 (by simp [capacity,writes])) (fit (layout.region "vadd_5") 8192 (by simp [capacity,writes])) fitsWidth (fitsWidth.trans (fit (layout.region "vcat_1") 16384 (by simp [capacity,writes])))
  have frame3 : Frames [((layout.region "vcat_1"), width)] s step3.val :=
    one_write (RotaryStages.KeyConcat.frame (stage3_layout layout) primitive width s)
  have words : MemoryAs step3.val (layout.region "vcat_1") width (fun _ => bf plus16) :=
    RotaryStages.KeyConcat.words (stage3_layout layout) primitive width s fitsWidth input0 input1
  refine ⟨step3.val, ?_, ?_, ?_⟩
  · exact trace3
  · exact words
  · exact frame3


theorem execute_stage3 (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vsub_1") 8192 (fun _ => bf plus16))
    (input1 : MemoryAs s (layout.region "vadd_5") 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      (RotaryStages.KeyConcat.code (stage3_layout layout) 16384).surfaceBody s t ∧
      MemoryAs t (layout.region "vcat_1") 16384 (fun _ => bf plus16) ∧
      Frames [(layout.region "vcat_1",16384)] s t :=
  execute_stage3_at 16384 (Nat.le_refl _) layout rest s fits input0 input1

#axiomsClean execute_stage3
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.KeyConcatenation
