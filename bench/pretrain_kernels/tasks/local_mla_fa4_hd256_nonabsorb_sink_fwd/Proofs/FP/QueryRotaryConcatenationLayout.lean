import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryRotaryConcatenation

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

def stage0_layout (layout : Layout) : RotaryStages.QueryEvenSumProduct.Layout :=
  ⟨layout.register 3, (layout.region "vmm_1"), (layout.region "vmul_14")⟩

def stage1_layout (layout : Layout) : RotaryStages.QueryOddSumProduct.Layout :=
  ⟨layout.register 4, (layout.region "vmm_1"), (layout.region "vmul_15")⟩

def stage2_layout (layout : Layout) : RotaryStages.QuerySum.Layout :=
  ⟨layout.register 5, (layout.region "vmul_14"), (layout.region "vmul_15"), (layout.region "vadd_4")⟩

def stage3_layout (layout : Layout) : RotaryStages.QueryConcat.Layout :=
  ⟨layout.register 6, (layout.region "vsub"), (layout.region "vadd_4"), (layout.region "vcat")⟩

def writes (layout : Layout) : List (RegionName × Nat) :=
  [((layout.region "vmul_14"), 65536), ((layout.region "vmul_15"), 65536), ((layout.region "vadd_4"), 65536), ((layout.region "vcat"), 131072)]

def capacity (layout : Layout) : List (RegionName × Nat) :=
  ((layout.region "vmm_1"), 524288) :: ((layout.region "vsub"), 65536) :: writes layout

def code (layout : Layout) : List ComputeStmt :=
  (RotaryStages.QueryEvenSumProduct.code (stage0_layout layout) 65536).surfaceBody ++
  (RotaryStages.QueryOddSumProduct.code (stage1_layout layout) 65536).surfaceBody ++
  (RotaryStages.QuerySum.code (stage2_layout layout) 65536).surfaceBody ++
  (RotaryStages.QueryConcat.code (stage3_layout layout) 131072).surfaceBody

theorem attach_stage {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (destination : RegionName) (width : Nat) (ran : Trace M bounds code s t)
    (words : MemoryAs t destination width (fun _ => bf plus16))
    (frame : Frames [(destination,width)] s t) :
    ∃ t, Trace M bounds code s t ∧ MemoryAs t destination width (fun _ => bf plus16) ∧
      Frames [(destination,width)] s t :=
  ⟨t,ran,words,frame⟩

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution.QueryConcatenation
