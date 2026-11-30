import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.GradientWords

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def backwardWeight (gate : Bool) (i : Nat) : FP.Value .bf16 :=
  weigh (if gate then rawGate (i*2048+1) else rawUp (i*2048+1))
def backwardInput (gate : Bool) (i : Nat) : FP.Value .bf16 :=
  sampleWord (if gate then positiveUp else positiveGate) i
def backwardTerm (gate : Bool) : FP.Value .fp32 :=
  if gate then gateTerm else upTerm

theorem backward_dot (n : Nat) (gate : Bool) (seed : FP.Value .fp32)
    (modelSeed : seed=zero32 ∨ seed=gateTerm) :
    dotFold (n+1) seed (fun i=>backwardInput gate i.val) (fun i=>backwardWeight gate i.val) =
      FP.add .ieeeValue seed (backwardTerm gate) := by
  apply dotFold_first
  · simp only [Fin.val_zero]
    cases gate <;> rfl
  · intro i
    have inactive : backwardInput gate i.succ.val=zero16 := by simp [backwardInput,sampleWord]
    rw [inactive]
    have productZero : product zero16 (backwardWeight gate i.succ.val)=zero32 :=
      weight_zero_gate_or_up gate _
    rw [productZero]
    rcases modelSeed with rfl|rfl <;> cases gate <;> decide +kernel

theorem wordDot_eq (n : Nat) (a b : Fin n → FP.Value .bf16) :
    wordDot n a b=dotFold n zero32 a b := rfl

attribute [local irreducible] dotFold in
theorem old_up_dot :
    wordDot 6144 (fun i=>backwardInput Bool.false i.val) (fun i=>backwardWeight Bool.false i.val)=upTerm := by
  rw [wordDot_eq, backward_dot 6143 Bool.false zero32 (Or.inl rfl)]
  decide +kernel

attribute [local irreducible] dotFold in
theorem old_gate_dot :
    wordDot 6144 (fun i=>backwardInput Bool.true i.val) (fun i=>backwardWeight Bool.true i.val)=gateTerm := by
  rw [wordDot_eq, backward_dot 6143 Bool.true zero32 (Or.inl rfl)]
  decide +kernel

def packedBackwardInput (i : Fin 12288) : FP.Value .bf16 :=
  if i.val<6144 then backwardInput Bool.true i.val else backwardInput Bool.false (i.val-6144)
def packedBackwardWeight (i : Fin 12288) : FP.Value .bf16 :=
  if i.val<6144 then backwardWeight Bool.true i.val else backwardWeight Bool.false (i.val-6144)

attribute [local irreducible] dotFold in
theorem new_backward_dot :
    wordDot 12288 packedBackwardInput packedBackwardWeight = FP.add .ieeeValue gateTerm upTerm := by
  rw [wordDot_eq]
  have a0 (i : Fin 6144) : packedBackwardInput (i.castAdd 6144)=backwardInput Bool.true i.val := by
    simp [packedBackwardInput, i.isLt]
  have a1 (i : Fin 6144) : packedBackwardInput (i.natAdd 6144)=backwardInput Bool.false i.val := by
    simp [packedBackwardInput, show ¬ 6144+i.val<6144 by omega]
  have b0 (i : Fin 6144) : packedBackwardWeight (i.castAdd 6144)=backwardWeight Bool.true i.val := by
    simp [packedBackwardWeight, i.isLt]
  have b1 (i : Fin 6144) : packedBackwardWeight (i.natAdd 6144)=backwardWeight Bool.false i.val := by
    simp [packedBackwardWeight, show ¬ 6144+i.val<6144 by omega]
  rw [dotFold_split 6144 6144]
  simp only [a0,a1,b0,b1]
  have first := (wordDot_eq 6144 (fun i=>backwardInput Bool.true i.val) (fun i=>backwardWeight Bool.true i.val)).symm.trans old_gate_dot
  rw [first,backward_dot 6143 Bool.false gateTerm (Or.inr rfl)]
  rfl

#axiomsClean backward_dot
#axiomsClean wordDot_eq
#axiomsClean old_up_dot
#axiomsClean old_gate_dot
#axiomsClean new_backward_dot
end
end VeriTile.Triton.FP.MLPBackwardDX
