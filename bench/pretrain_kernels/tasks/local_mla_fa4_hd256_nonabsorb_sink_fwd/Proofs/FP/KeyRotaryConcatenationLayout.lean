import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyRotaryConcatenation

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

def stage0_layout (layout : Layout) : RotaryStages.KeyEvenSumProduct.Layout :=
  ⟨layout.register 10, (layout.region "vmm_2"), (layout.region "vmul_18")⟩

def stage1_layout (layout : Layout) : RotaryStages.KeyOddSumProduct.Layout :=
  ⟨layout.register 11, (layout.region "vmm_2"), (layout.region "vmul_19")⟩

def stage2_layout (layout : Layout) : RotaryStages.KeySum.Layout :=
  ⟨layout.register 12, (layout.region "vmul_18"), (layout.region "vmul_19"), (layout.region "vadd_5")⟩

def stage3_layout (layout : Layout) : RotaryStages.KeyConcat.Layout :=
  ⟨layout.register 13, (layout.region "vsub_1"), (layout.region "vadd_5"), (layout.region "vcat_1")⟩

def writes (layout : Layout) : List (RegionName × Nat) :=
  [((layout.region "vmul_18"), 8192), ((layout.region "vmul_19"), 8192), ((layout.region "vadd_5"), 8192), ((layout.region "vcat_1"), 16384)]

def capacity (layout : Layout) : List (RegionName × Nat) :=
  ((layout.region "vmm_2"), 81920) :: ((layout.region "vsub_1"), 8192) :: writes layout

def code (layout : Layout) : List ComputeStmt :=
  (RotaryStages.KeyEvenSumProduct.code (stage0_layout layout) 8192).surfaceBody ++
  (RotaryStages.KeyOddSumProduct.code (stage1_layout layout) 8192).surfaceBody ++
  (RotaryStages.KeySum.code (stage2_layout layout) 8192).surfaceBody ++
  (RotaryStages.KeyConcat.code (stage3_layout layout) 16384).surfaceBody

theorem attach_stage {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (destination : RegionName) (width : Nat) (ran : Trace M bounds code s t)
    (words : MemoryAs t destination width (fun _ => bf plus16))
    (frame : Frames [(destination,width)] s t) :
    ∃ t, Trace M bounds code s t ∧ MemoryAs t destination width (fun _ => bf plus16) ∧
      Frames [(destination,width)] s t :=
  ⟨t,ran,words,frame⟩

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.KeyConcatenation
