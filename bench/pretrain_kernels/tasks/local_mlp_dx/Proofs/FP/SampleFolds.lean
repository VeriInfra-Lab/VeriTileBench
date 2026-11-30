import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.SparseDot

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def sampleWord (active : FP.Value .bf16) (i : Nat) : FP.Value .bf16 :=
  if i=0 then active else zero16

def SampleWeight (x : FP.Value .bf16) : Prop :=
  x=weigh gateParameter ∨ x=weigh gateNext ∨ x=weigh upParameter ∨
    x=weigh upNext ∨ x=weigh upstreamParameter ∨ x=zero16

theorem raw_gate_weights (i : Nat) : SampleWeight (weigh (rawGate i)) := by
  unfold rawGate
  split
  · simp [SampleWeight]
  · split
    · simp [SampleWeight]
    · simp [SampleWeight,weights.2.2.2]

theorem raw_up_weights (i : Nat) : SampleWeight (weigh (rawUp i)) := by
  unfold rawUp
  split
  · simp [SampleWeight]
  · split
    · simp [SampleWeight]
    · simp [SampleWeight,weights.2.2.2]

theorem raw_down_weights (i : Nat) : SampleWeight (weigh (rawDown i)) := by
  unfold rawDown
  split
  · simp [SampleWeight]
  · simp [SampleWeight,weights.2.2.2]

theorem dot_sample_forward (n : Nat) (b : Fin (n+1) → FP.Value .bf16)
    (finite : ∀ i, SampleWeight (b i))
    (expected : FP.Value .bf16)
    (expected_value : expected=positiveGate ∨ expected=positiveUp ∨ expected=positiveDY ∨ expected=zero16)
    (first : b 0=expected) :
    FP.cast .bf16 .ieeeValue (wordDot (n+1) (fun i=>activationInput i.val) b)=expected := by
  have run : dotFold (n+1) zero32 (fun i=>activationInput i.val) b=widen expected := by
    apply dotFold_first
    · rw [first]
      change FP.add .ieeeValue zero32 (product one16 expected)=widen expected
      rcases expected_value with rfl|rfl|rfl|rfl <;> decide +kernel
    · intro j
      have z : activationInput j.succ.val=zero16 := by simp [activationInput]
      rw [z,dot_zeroProduct_right _ (finite j.succ)]
      rcases expected_value with rfl|rfl|rfl|rfl <;> decide +kernel
  change FP.cast .bf16 .ieeeValue (dotFold (n+1) zero32 (fun i=>activationInput i.val) b)=expected
  rw [run]
  rcases expected_value with rfl|rfl|rfl|rfl <;> decide +kernel

theorem sample_gate_first (i : Fin 6144) :
    weigh (rawGate (i.val*2048)) = sampleWord positiveGate i.val := by
  by_cases z : i.val=0
  · simp [rawGate,sampleWord,z,weights.1]
  · have one : i.val*2048≠1 := by omega
    have nonzero : i.val*2048≠0 := by omega
    simp [rawGate,sampleWord,z,one,nonzero,weights.2.2.2]

theorem sample_up_first (i : Fin 6144) :
    weigh (rawUp (i.val*2048)) = sampleWord positiveUp i.val := by
  by_cases z : i.val=0
  · simp [rawUp,sampleWord,z,weights.2.1]
  · have one : i.val*2048≠1 := by omega
    have nonzero : i.val*2048≠0 := by omega
    simp [rawUp,sampleWord,z,one,nonzero,weights.2.2.2]

theorem sample_down_first (i : Fin 6144) :
    weigh (rawDown i.val) = sampleWord positiveDY i.val := by
  by_cases z : i.val=0 <;> simp [rawDown,sampleWord,z,weights.2.2.1,weights.2.2.2]

theorem sample_expected (a : FP.Value .bf16) (i : Nat)
    (h : a=positiveGate ∨ a=positiveUp ∨ a=positiveDY) :
    sampleWord a i=positiveGate ∨ sampleWord a i=positiveUp ∨ sampleWord a i=positiveDY ∨ sampleWord a i=zero16 := by
  unfold sampleWord
  split
  · exact h.elim Or.inl <| fun hh=>Or.inr (hh.elim Or.inl (fun hi=>Or.inr (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inr rfl))

#axiomsClean raw_gate_weights
#axiomsClean raw_up_weights
#axiomsClean raw_down_weights
#axiomsClean dot_sample_forward
#axiomsClean sample_gate_first
#axiomsClean sample_up_first
#axiomsClean sample_down_first
#axiomsClean sample_expected
end
end VeriTile.Triton.FP.MLPBackwardDX
