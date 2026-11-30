import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.OriginalWords
namespace VeriTile.Triton.FP.KVCacheDecode
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport execution execution_zero source resultValues)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 180000
attribute [local irreducible] ComputeKernel.surfaceBody execution resultValues

theorem original_fragment (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (heads seq depth : Nat) (pos : 0<seq) (depthPos : 0<depth) (s : State Carrier)
    (word : FP.Structural.Value Carrier .bf16)
    (observed : resultValues M dot supports Bool.false s.mem seq depth 0
      (⟨0,pos⟩,⟨0,depthPos⟩,PUnit.unit)=word) :
    ∃ t, run M (source Bool.false (heads+1) seq depth).surfaceBody s=some t ∧
      t.mem "out" 0=Cell.mk .bf16 word := by
  let done := execution M dot supports Bool.false (heads+1) seq depth pos s
  refine ⟨done.val,done.property,?_⟩
  exact (execution_zero M dot supports Bool.false heads seq depth pos depthPos s).trans
    (congrArg (Cell.mk .bf16) observed)

#axiomsClean original_fragment
end
end VeriTile.Triton.FP.KVCacheDecode
