import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.SampleFolds

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

def sampleSigma (i : Nat) : FP.Value .fp32 := if i=0 then one32 else half

theorem sigma_word (rest : Algebra Carrier) (p : Option ComputeDType) (i : Nat) :
    (profile (witnessRest rest)).unary p .sigmoid (value32 (widen (sampleWord positiveGate i))) =
      value32 (sampleSigma i) := by
  by_cases z : i=0
  · simpa only [sampleWord,sampleSigma,z,if_true] using sigmoid_gate rest p
  · have w : widen zero16=zero32 := by decide +kernel
    simpa only [sampleWord,sampleSigma,z,if_false,w] using sigmoid_zero rest p

theorem sample_silu (i : Nat) :
    FP.mul .ieeeValue (widen (sampleWord positiveGate i)) (sampleSigma i) =
      widen (sampleWord positiveGate i) := by
  by_cases z : i=0 <;> (simp only [sampleWord,sampleSigma,z,if_true,if_false]; decide +kernel)

theorem sample_upstream_gate (i : Nat) :
    FP.mul .ieeeValue (widen (sampleWord positiveDY i)) (widen (sampleWord positiveGate i)) =
      widen (sampleWord positiveGate i) := by
  by_cases z : i=0 <;> (simp only [sampleWord,z,if_true,if_false]; decide +kernel)

theorem sample_upstream_up (i : Nat) :
    FP.mul .ieeeValue (widen (sampleWord positiveDY i)) (widen (sampleWord positiveUp i)) =
      widen (sampleWord positiveUp i) := by
  by_cases z : i=0 <;> (simp only [sampleWord,z,if_true,if_false]; decide +kernel)

theorem sample_silu_grad (i : Nat) :
    FP.mul .ieeeValue (FP.mul .ieeeValue (widen (sampleWord positiveUp i)) (sampleSigma i))
      (FP.add .ieeeValue one32
        (FP.mul .ieeeValue (widen (sampleWord positiveGate i)) (FP.sub .ieeeValue one32 (sampleSigma i)))) =
      widen (sampleWord positiveUp i) := by
  by_cases z : i=0 <;> (simp only [sampleWord,sampleSigma,z,if_true,if_false]; decide +kernel)

theorem sample_narrow (i : Nat) (w : FP.Value .bf16)
    (chosen : w=positiveGate ∨ w=positiveUp) :
    FP.cast .bf16 .ieeeValue (widen (sampleWord w i))=sampleWord w i := by
  rcases chosen with rfl|rfl <;> by_cases z : i=0 <;>
    (simp only [sampleWord,z,if_true,if_false]; decide +kernel)

#axiomsClean sigma_word
#axiomsClean sample_silu
#axiomsClean sample_upstream_gate
#axiomsClean sample_upstream_up
#axiomsClean sample_silu_grad
#axiomsClean sample_narrow
end
end VeriTile.Triton.FP.MLPBackwardDX
