import bench.bug_detection.tasks.moe__s16.Proofs.FP.Probability
import bench.bug_detection.tasks.moe__s16.Proofs.FP.RouteMemory
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm
  (profile p32 half32 scale32 epsilon32 matrixScatter_frame matrixScatter_at read_word zero_literal)
noncomputable section
set_option maxHeartbeats 4000000

private theorem six_halves :
    (List.finRange 6).foldl (fun a _=>FP.add .ieeeValue a half32) zero32 =
      FP.Value.ofBits .fp32 0x40400000 := by decide +kernel

private theorem epsilon_literal (rest : Algebra Carrier) :
    (profile rest).literal p32 .real 0.00000000000000000001=value32 epsilon32 := by
  unfold profile
  simp only [if_neg (by norm_num : (0.00000000000000000001:ℝ)≠2.826),if_pos rfl,if_true]

private theorem scale_literal (rest : Algebra Carrier) :
    (profile rest).literal p32 .real 2.826=value32 scale32 := by
  change (if (2.826:ℝ)=2.826 then value32 scale32 else _)=_
  rw [if_pos rfl]

theorem constant_scores (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier)
    (routed : Routed tokens s.mem 6) :
    topValues (profile rest) tokens s.mem=fun _=>value32 half32 := by
  funext i
  unfold topValues
  rw [routed.score i.1 i.2.1.val i.2.1.isLt,read_word]
  rfl

theorem weight_word (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier)
    (routed : Routed tokens s.mem 6) (i : TileIndex [tokens,6]) :
    allWeights (profile rest) tokens s.mem i=value32 routeWeight := by
  unfold allWeights scaledWeight normalizeTop
  rw [constant_scores rest tokens s routed]
  have total : (profile rest).reduceSum p32 (shape:=[tokens,6]) 1 Bool.true (fun _=>value32 half32)
      (i.1,0,PUnit.unit) = value32 (FP.Value.ofBits .fp32 0x40400000) :=
    congrArg value32 six_halves
  rw [total,epsilon_literal,scale_literal]
  rfl

theorem probability_written (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier)
    (routed : Routed tokens s.mem 6) (token : Fin tokens) (slot : Fin 6) :
    (probabilityState (profile rest) tokens s).mem "route_prob" (token.val*6+slot.val) =
      Cell.mk .real (value32 routeWeight) := by
  rw [probability_memory,matrixScatter_frame _ _ _ (by decide : ("route_prob" : RegionName)≠"out")]
  rw [matrixScatter_at]
  rw [weight_word rest tokens s routed]

theorem probability_zero_written (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier)
    (token : Fin tokens) (lane : Fin 2048) :
    (probabilityState (profile rest) tokens s).mem "out" (token.val*2048+lane.val) =
      Cell.mk .bf16 (value16 zero16) := by
  rw [probability_memory,matrixScatter_at]
  simp only [zeroTile,zero_literal]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_zero

#axiomsClean weight_word
#axiomsClean probability_written
#axiomsClean probability_zero_written
end
end VeriTile.Triton.FP.MoEPacked
