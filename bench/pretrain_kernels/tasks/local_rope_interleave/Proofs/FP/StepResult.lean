import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

/-- A successful source stage with checked access bounds and its relevant
readback. Intermediate states stay opaque during composition. -/
structure StepResult (rest : Algebra Word) (b : RegionName→Nat)
    (code : List ComputeStmt) (written : RegionName) (cells : Nat)
    (s x : State Word) (observed : State Word→Prop) : Prop where
  trace : Trace (PairModel rest) b code s x
  frame : ∀ (r : RegionName) (j : Nat), r ≠ written ∨ cells ≤ j → x.mem r j=s.mem r j
  values : observed x

end
end VeriTile.Triton.FP.RopeLayout.Interleave
