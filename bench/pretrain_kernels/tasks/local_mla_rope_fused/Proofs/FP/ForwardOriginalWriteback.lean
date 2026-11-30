import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep30
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal31
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] ComputeKernel.surfaceBody original31 widthOriginal31

attribute [local irreducible] runOriginal31 in
private theorem traceOriginal31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    Trace (model rest) b original31.surfaceBody s (runOriginal31 rest 196608 s).val := by
  let next := runOriginal31 rest 196608 s
  have executed : Trace (model rest) b (widthOriginal31 196608).surfaceBody s next.val := by
      constructor
      · exact next.property
      · exact safeOriginal31 rest 196608 s b
          (fit "vcat_7" 196608 (by decide)) (Nat.le_refl _) (fit "out" 196608 (by decide))
  have same : (widthOriginal31 196608).surfaceBody = original31.surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal31_exact
  exact same ▸ executed

attribute [local irreducible] runOriginal31 in
theorem executeOriginal31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original31.surfaceBody "out" 196608 s t :=
  packStep (model rest) b original31.surfaceBody "out" 196608
    s (runOriginal31 rest 196608 s).val (traceOriginal31 rest b fit s)
    (frameOriginal31 rest 196608 s)

#axiomsClean executeOriginal31

end
end VeriTile.Triton.FP.MLARotary.Forward
