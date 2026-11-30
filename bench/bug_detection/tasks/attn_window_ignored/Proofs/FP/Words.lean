import bench.bug_detection.tasks.attn_window_ignored.Proofs.FP.Model
namespace VeriTile.Bench.BugDetection.attn_window_ignored.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

def visible (candidate : Bool) (j : Fin 16) : Prop :=
  j.val ≤ 8 ∧ (candidate = Bool.true ∨ j.val ≠ 0)

instance (c : Bool) (j : Fin 16) : Decidable (visible c j) := by unfold visible; infer_instance

def scoreWord (c : Bool) (j : Fin 16) : FP.Value .fp32 :=
  if visible c j then zero32 else inf32

def eWord (c : Bool) (j : Fin 16) : FP.Value .fp32 :=
  if visible c j then one32 else zero32

def totalWord (c : Bool) : FP.Value .fp32 :=
  FP.Value.ofBits .fp32 (if c then 0x41100000 else 0x41000000)

def pWord (c : Bool) (j : Fin 16) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord c j) (totalWord c))

def vWord (j : Fin 16) : FP.Value .bf16 := if j.val=0 then one16 else zero16

def resultWord16 (c : Bool) : FP.Value .bf16 :=
  if c then FP.Value.ofBits .bf16 0x3de4 else zero16

def resultWord32 (c : Bool) : FP.Value .fp32 := FP.cast .fp32 .ieeeValue (resultWord16 c)

theorem scores_max (c : Bool) :
    (List.finRange 16).foldl (fun acc j => FP.MaximumExact.maximumValue acc (scoreWord c j)) inf32=zero32 := by
  cases c <;> decide +kernel

theorem exponent_at (rest : Algebra Carrier) (c : Bool) (j : Fin 16) :
    FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (scoreWord c j) zero32)=eWord c j := by
  unfold scoreWord eWord
  by_cases active : visible c j <;> simp only [active, ↓reduceIte,zero_sub_zero,inf_sub_zero,exp_zero,exp_inf]

theorem exponent_sum (c : Bool) :
    (List.finRange 16).foldl (fun acc j => FP.add .ieeeValue acc (eWord c j)) zero32=totalWord c := by
  cases c <;> decide +kernel

theorem divide_at (c : Bool) (j : Fin 16) :
    FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord c j) (totalWord c))=pWord c j := rfl

theorem final_dot (c : Bool) : wordDot 16 (pWord c) vWord=resultWord32 c := by
  cases c <;> decide +kernel

theorem narrow_result (c : Bool) :
    FP.cast .bf16 .ieeeValue (resultWord32 c) = resultWord16 c := by
  cases c <;> decide +kernel

#axiomsClean scores_max
#axiomsClean exponent_at
#axiomsClean exponent_sum
#axiomsClean divide_at
#axiomsClean final_dot
#axiomsClean narrow_result
end
end VeriTile.Bench.BugDetection.attn_window_ignored.SourceGraph
