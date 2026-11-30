import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardStep30
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate31
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] ComputeKernel.surfaceBody candidate31 widthCandidate31

attribute [local irreducible] runCandidate31 in
private theorem traceCandidate31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    Trace (model rest) b candidate31.surfaceBody s (runCandidate31 rest 196608 s).val := by
  let next := runCandidate31 rest 196608 s
  have executed : Trace (model rest) b (widthCandidate31 196608).surfaceBody s next.val := by
      constructor
      · exact next.property
      · exact safeCandidate31 rest 196608 s b
          (fit "candidate_vcat_6" 196608 (by decide)) (Nat.le_refl _) (fit "out" 196608 (by decide))
  have same : (widthCandidate31 196608).surfaceBody = candidate31.surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthCandidate31_exact
  exact same ▸ executed

attribute [local irreducible] runCandidate31 in
theorem executeCandidate31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate31.surfaceBody "out" 196608 s t :=
  packStep (model rest) b candidate31.surfaceBody "out" 196608
    s (runCandidate31 rest 196608 s).val (traceCandidate31 rest b fit s)
    (frameCandidate31 rest 196608 s)

#axiomsClean executeCandidate31

end
end VeriTile.Triton.FP.MLARotary.Forward
