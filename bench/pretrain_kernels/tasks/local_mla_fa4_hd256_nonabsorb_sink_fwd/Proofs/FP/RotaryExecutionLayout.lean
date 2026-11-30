import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 26000000

structure Layout where
  scratchPrefix : String
  firstRegister : Nat

def Layout.region (layout : Layout) (name : String) : RegionName :=
  ⟨layout.scratchPrefix ++ name⟩

def originalLayout : Layout := ⟨"",40⟩
def candidateLayout : Layout := ⟨"candidate_",37⟩

def Layout.register (layout : Layout) (delta : Nat) : String :=
  "r" ++ toString (layout.firstRegister + delta)

theorem one_write {s t : State Word} {r : RegionName} {n : Nat}
    (frame : ∀ q i, q ≠ r ∨ n ≤ i → t.mem q i = s.mem q i) :
    Frames [(r,n)] s t :=
  fun q i outside => frame q i (outside (r,n) (by simp))

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution
