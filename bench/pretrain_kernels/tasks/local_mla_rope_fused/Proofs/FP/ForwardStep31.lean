import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginalWriteback
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidateWriteback
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair31
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] ComputeKernel.surfaceBody original31 candidate31 widthOriginal31 widthCandidate31

private theorem transport_run {M : Algebra Word} {a b : ComputeKernel}
    {s t : State Word} (same : a = b) (ran : run M a.surfaceBody s = some t) :
    run M b.surfaceBody s = some t :=
  same ▸ ran

private theorem transport_output {x y x' y' : State Word}
    (old : x = x') (new : y = y')
    (agrees : ∀ j, j < 196608 → x'.mem "out" j = y'.mem "out" j) :
    ∀ j, j < 196608 → x.mem "out" j = y.mem "out" j := by
  subst x
  subst y
  exact agrees

attribute [local irreducible] runOriginal31 in
private theorem original_state (rest : Algebra Word) (bounds : RegionName → Nat)
    (s result : State Word)
    (written : WriteStep (model rest) bounds original31.surfaceBody "out" 196608 s result) :
    result = (runOriginal31 rest 196608 s).val := by
  have executed : run (model rest) original31.surfaceBody s = some (runOriginal31 rest 196608 s).val :=
    transport_run widthOriginal31_exact (runOriginal31 rest 196608 s).property
  exact resultOfRun written executed

attribute [local irreducible] runCandidate31 in
private theorem candidate_state (rest : Algebra Word) (bounds : RegionName → Nat)
    (s result : State Word)
    (written : WriteStep (model rest) bounds candidate31.surfaceBody "out" 196608 s result) :
    result = (runCandidate31 rest 196608 s).val := by
  have executed : run (model rest) candidate31.surfaceBody s = some (runCandidate31 rest 196608 s).val :=
    transport_run widthCandidate31_exact (runCandidate31 rest 196608 s).property
  exact resultOfRun written executed

attribute [local irreducible] runOriginal31 runCandidate31 in
theorem agree31 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original31.surfaceBody "out" 196608 s x)
    (right : WriteStep (model rest) b candidate31.surfaceBody "out" 196608 t y)
    (a30 : Q64 "vcat_7" "candidate_vcat_6" s t)
    : ∀ j, j<196608 → x.mem "out" j=y.mem "out" j :=
  @transport_output x y (runOriginal31 rest 196608 s).val (runCandidate31 rest 196608 t).val
    (original_state rest b s x left) (candidate_state rest b t y right)
    (paired31 rest s t a30)

#axiomsClean agree31
end
end VeriTile.Triton.FP.MLARotary.Forward
