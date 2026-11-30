import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Counts
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

def visible (row key : Nat) : Bool := decide (key ≤ row)

def visibleLanes (row : Nat) : List Bool :=
  (List.finRange 128).map (fun key=>visible row key.val)

def countVisible (row : Nat) : Nat := visibleCount (visibleLanes row)
def causalScore (row key : Nat) : FP.Value .fp32 :=
  if visible row key then score32 else inf32

theorem visible_count_positive (row : Nat) : 0<countVisible row := by
  unfold countVisible visibleLanes
  rw [show (128 : Nat)=127+1 from rfl,List.finRange_succ_eq_map,List.map_cons]
  simp [visibleCount,visible]

theorem visible_count_bounded (row : Nat) : countVisible row≤128 := by
  have h := visible_count_le_length (visibleLanes row)
  simpa [countVisible,visibleLanes] using h

private theorem peak_self : FP.MaximumExact.maximumValue score32 score32=score32 := by decide +kernel

theorem causal_maximum (row : Nat) :
    (List.finRange 128).foldl (fun acc key=>FP.MaximumExact.maximumValue acc (causalScore row key.val)) inf32=
      score32 := by
  rw [show (128 : Nat)=127+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  simp only [causalScore,visible,Fin.val_zero,Nat.zero_le,decide_true,if_true,new_softmax_words.1]
  apply fold_fixed
  intro key _
  by_cases present : key.val≤row
  · simp [present,peak_self]
  · simp [present,new_softmax_words.2.1]

theorem causal_total (row : Nat) :
    (List.finRange 128).foldl (fun acc key=>FP.add .ieeeValue acc (laneWeight (visible row key.val))) zero32=
      countWord (countVisible row) := by
  have h := counted_sum (visibleLanes row) 0 (by simp [visibleLanes])
  simpa only [visibleLanes,List.foldl_map,Function.comp_apply,Nat.zero_add,count_word_zero,countVisible] using h

theorem causal_exponential (rest : Algebra Carrier) (row key : Nat) :
    (selected rest).unary (some .fp32) .exp
      ((selected rest).binary (some .fp32) .real .sub
        (value32 (causalScore row key)) (value32 score32)) =
      value32 (laneWeight (visible row key)) := by
  change (selected rest).unary (some .fp32) .exp (value32 (FP.sub .ieeeValue (causalScore row key) score32))=_
  cases present : visible row key
  · simp only [causalScore,laneWeight,present,Bool.false_eq_true,if_false,new_softmax_words.2.2.2,exp_inf_selected]
  · simp only [causalScore,laneWeight,present,if_true,new_softmax_words.2.2.1,exp_zero_selected]

def causalProbability (row key : Nat) : FP.Value .fp32 :=
  FP.div .ieeeValue (laneWeight (visible row key)) (countWord (countVisible row))

theorem causal_probability_zero (row key : Nat) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (causalProbability row key))) zero32 =
      zero32 := by
  have hp := visible_count_positive row
  have hb := visible_count_bounded row
  let denom : Fin 128 := ⟨countVisible row-1,by omega⟩
  have eq : denom.val+1=countVisible row := by dsimp [denom]; omega
  have h := probability_zero_product denom (visible row key)
  rw [eq] at h
  exact h

theorem softmax_first_block_tile (z : Nat) (within : z<16384) (key : Fin 128) :
    softmaxTileAddress z key.val=z/128*128+key.val := by
  have hk:=key.isLt
  unfold softmaxTileAddress
  omega

theorem softmax_first_block_query (z : Nat) (within : z<16384) : softmaxQueryAddress z=z := by
  unfold softmaxQueryAddress
  omega

#axiomsClean visible_count_positive
#axiomsClean visible_count_bounded
#axiomsClean causal_maximum
#axiomsClean causal_total
#axiomsClean causal_exponential
#axiomsClean causal_probability_zero
end
end VeriTile.Triton.FP.TEMlaPair.Forward
