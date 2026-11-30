import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Source
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Words

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32)
open VeriTile.Triton.FP.MoETopKRenorm (p32 Axes xValues widenX routerValues xWord singleWord)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def shiftedLogit : FP.Value .fp32 := FP.Value.ofBits .fp32 0xc3800000

def zero : FP.Value .fp32 := FP.Value.zero .fp32

theorem shifted_logit_value : shiftedLogit.toRat? = some (-256) := by decide +kernel

def inverseExperts : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3c000000

/-- The eight typed inputs. Each router row has one nonzero coefficient. -/
def routerWord (i : Nat) : FP.Value .fp32 := if i%2048=0 then shiftedLogit else zero

theorem uniform_sigmoid_interval :
    0 < 1/(1+Real.exp 256) ∧ 1/(1+Real.exp 256) < 1/(2:ℝ)^150 := by
  have exp_pos := Real.exp_pos 256
  have underflow := VeriTile.Triton.FP.FiniteMaskAttention.underflow (-256) (by norm_num)
  have left : 1/(1+Real.exp 256) < 1/Real.exp 256 :=
    one_div_lt_one_div_of_lt exp_pos (by linarith)
  have reciprocal : 1/Real.exp 256=Real.exp (-256) := by rw [Real.exp_neg,one_div]
  rw [reciprocal] at left
  exact ⟨by positivity,left.trans underflow.2⟩

def uniformScore (candidate : Bool) : FP.Value .fp32 :=
  if candidate then inverseExperts else zero

def uniformWeight (candidate : Bool) : FP.Value .bf16 :=
  let word := uniformScore candidate
  let sum := (List.finRange 6).foldl (fun acc _ => FP.add .ieeeValue acc word) zero
  let eps := FP.round .fp32 .ieeeValue (1 / 100000000000000000000 : Rat)
  let scale := FP.round .fp32 .ieeeValue (2826 / 1000 : Rat)
  FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue
    (FP.div .ieeeValue word (FP.add .ieeeValue sum eps)) scale)

theorem uniform_weight_false :
    uniformWeight Bool.false = FP.Value.zero .bf16 := by decide +kernel

theorem uniform_weight_true :
    uniformWeight Bool.true = FP.Value.ofBits .bf16 0x3ef1 := by decide +kernel

theorem uniform_weight_difference :
    uniformWeight Bool.false ≠ uniformWeight Bool.true := by decide +kernel

#axiomsClean uniform_sigmoid_interval
#axiomsClean uniform_weight_difference

end
end VeriTile.Triton.FP.RouterSoftmaxSwap
