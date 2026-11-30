import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryDifference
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

private def stage0_layout (layout : Layout) : RotaryStages.QueryEvenProduct.Layout :=
  ⟨layout.register 0, (layout.region "vmm_1"), (layout.region "vmul_12")⟩

private def stage1_layout (layout : Layout) : RotaryStages.QueryOddProduct.Layout :=
  ⟨layout.register 1, (layout.region "vmm_1"), (layout.region "vmul_13")⟩

private def stage2_layout (layout : Layout) : RotaryStages.QueryDifference.Layout :=
  ⟨layout.register 2, (layout.region "vmul_12"), (layout.region "vmul_13"), (layout.region "vsub")⟩

def writes (layout : Layout) : List (RegionName × Nat) :=
  [((layout.region "vmul_12"), 65536), ((layout.region "vmul_13"), 65536), ((layout.region "vsub"), 65536)]

def capacity (layout : Layout) : List (RegionName × Nat) :=
  ((layout.region "vmm_1"), 524288) :: writes layout

def code (layout : Layout) : List ComputeStmt :=
  (RotaryStages.QueryEvenProduct.code (stage0_layout layout) 65536).surfaceBody ++
  (RotaryStages.QueryOddProduct.code (stage1_layout layout) 65536).surfaceBody ++
  (RotaryStages.QueryDifference.code (stage2_layout layout) 65536).surfaceBody

attribute [local irreducible] RotaryStages.QueryEvenProduct.run RotaryStages.QueryOddProduct.run RotaryStages.QueryDifference.run in
theorem execute (layout : Layout) (rest : Algebra Word) (s : State Word)
    (fits : (capacity layout).all (fun q => decide (q.2 ≤ bounds q.1)) = Bool.true)
    (input0 : MemoryAs s (layout.region "vmm_1") 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (code layout) s t ∧
      MemoryAs t (layout.region "vsub") 65536 (fun _ => bf plus16) ∧ Frames (writes layout) s t := by
  let stageModel := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest stageModel
  have fit (r : RegionName) (n : Nat) (listed : (r,n) ∈ capacity layout) : n ≤ bounds r :=
    of_decide_eq_true (List.all_eq_true.mp fits (r,n) listed)
  let step0 := RotaryStages.QueryEvenProduct.run (stage0_layout layout) stageModel 65536 s
  have trace0 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryEvenProduct.code (stage0_layout layout) 65536).surfaceBody s step0.val := by
    constructor
    · exact step0.property
    · exact RotaryStages.QueryEvenProduct.safe (stage0_layout layout) stageModel 65536 s bounds
        (fit (layout.region "vmm_1") 524288 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vmul_12") 65536 (by simp [capacity,writes]))
  have frame0 : Frames [((layout.region "vmul_12"), 65536)] s step0.val :=
    one_write (RotaryStages.QueryEvenProduct.frame (stage0_layout layout) stageModel 65536 s)
  have words0 : MemoryAs step0.val (layout.region "vmul_12") 65536 (fun _ => bf plus16) :=
    RotaryStages.QueryEvenProduct.words (stage0_layout layout) stageModel 65536 s (Nat.le_refl _) input0
  let step1 := RotaryStages.QueryOddProduct.run (stage1_layout layout) stageModel 65536 step0.val
  have trace1 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryOddProduct.code (stage1_layout layout) 65536).surfaceBody step0.val step1.val := by
    constructor
    · exact step1.property
    · exact RotaryStages.QueryOddProduct.safe (stage1_layout layout) stageModel 65536 step0.val bounds
        (fit (layout.region "vmm_1") 524288 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vmul_13") 65536 (by simp [capacity,writes]))
  have frame1 : Frames [((layout.region "vmul_13"), 65536)] step0.val step1.val :=
    one_write (RotaryStages.QueryOddProduct.frame (stage1_layout layout) stageModel 65536 step0.val)
  have source1_0 := retain_words frame0
    (by simp [Layout.region,String.append_right_inj]) input0
  have words1 : MemoryAs step1.val (layout.region "vmul_13") 65536 (fun _ => bf plus16) :=
    RotaryStages.QueryOddProduct.words (stage1_layout layout) stageModel 65536 step0.val (Nat.le_refl _) source1_0
  let step2 := RotaryStages.QueryDifference.run (stage2_layout layout) primitive 65536 step1.val
  have trace2 : Trace (SinkPreparation.model rest) bounds
      (RotaryStages.QueryDifference.code (stage2_layout layout) 65536).surfaceBody step1.val step2.val := by
    constructor
    · exact step2.property
    · exact RotaryStages.QueryDifference.safe (stage2_layout layout) primitive 65536 step1.val bounds
        (fit (layout.region "vmul_12") 65536 (by simp [capacity,writes])) (fit (layout.region "vmul_13") 65536 (by simp [capacity,writes])) (Nat.le_refl _) (fit (layout.region "vsub") 65536 (by simp [capacity,writes]))
  have frame2 : Frames [((layout.region "vsub"), 65536)] step1.val step2.val :=
    one_write (RotaryStages.QueryDifference.frame (stage2_layout layout) primitive 65536 step1.val)
  have source2_0 := retain_words frame1
    (by simp [Layout.region,String.append_right_inj]) words0
  have words2 : MemoryAs step2.val (layout.region "vsub") 65536 (fun _ => bf plus16) :=
    RotaryStages.QueryDifference.words (stage2_layout layout) primitive 65536 step1.val (Nat.le_refl _) source2_0 words1
  refine ⟨step2.val,?_,words2,?_⟩
  · exact ((trace0.concat trace1).concat trace2)
  · exact ((frame0.append frame1).append frame2)

#axiomsClean execute

theorem original_source :
    (Kernels.original.surfaceBody.drop 213).take 15 =
      code originalLayout := rfl

#axiomsClean original_source

theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 196).take 15 =
      code candidateLayout := rfl

#axiomsClean candidate_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryDifference
