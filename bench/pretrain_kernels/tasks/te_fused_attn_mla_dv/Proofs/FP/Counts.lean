import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Row
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def countWord (n : Nat) : FP.Value .fp32 := FP.round .fp32 .ieeeValue (n : Rat)

def laneWeight (active : Bool) : FP.Value .fp32 :=
  if active then one32 else zero32

def visibleCount : List Bool → Nat
  | [] => 0
  | active::tail => (if active then 1 else 0) + visibleCount tail

theorem visible_count_le_length (xs : List Bool) :
    visibleCount xs≤xs.length := by
  induction xs with
  | nil => decide
  | cons active tail bound =>
    cases active <;> simp [visibleCount] <;> omega

private theorem add_no_key : ∀ n : Fin 129,
    FP.add .ieeeValue (countWord n.val) zero32=countWord n.val := by decide +kernel

private theorem add_one_key : ∀ n : Fin 128,
    FP.add .ieeeValue (countWord n.val) one32=countWord (n.val+1) := by decide +kernel

theorem counted_sum (xs : List Bool) (prior : Nat) (within : prior+xs.length ≤ 128) :
    xs.foldl (fun acc active=>FP.add .ieeeValue acc (laneWeight active)) (countWord prior) =
      countWord (prior+visibleCount xs) := by
  induction xs generalizing prior with
  | nil => simp [visibleCount]
  | cons h t step =>
    have budget : prior + (t.length+1)≤128 := within
    cases h
    · rw [List.foldl_cons]
      change t.foldl _ (FP.add .ieeeValue (countWord prior) zero32)=countWord (prior+visibleCount (Bool.false::t))
      rw [add_no_key ⟨prior,by omega⟩,step prior (by omega)]
      simp [visibleCount]
    · rw [List.foldl_cons]
      change t.foldl _ (FP.add .ieeeValue (countWord prior) one32)=countWord (prior+visibleCount (Bool.true::t))
      rw [add_one_key ⟨prior,by omega⟩,step (prior+1) (by omega)]
      simp [visibleCount,Nat.add_assoc]

theorem count_word_zero : countWord 0=zero32 := by decide +kernel

/-- Every nonempty causal row has a finite nonnegative probability. For the
zero output-gradient sample its BF16 value contributes positive zero. -/
theorem probability_zero_product : ∀ (n : Fin 128) (active : Bool),
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue
        (FP.div .ieeeValue (laneWeight active) (countWord (n.val+1))))) zero32=zero32 := by
  decide +kernel

#axiomsClean counted_sum
#axiomsClean probability_zero_product
end
end VeriTile.Triton.FP.TEMlaPair.Forward
