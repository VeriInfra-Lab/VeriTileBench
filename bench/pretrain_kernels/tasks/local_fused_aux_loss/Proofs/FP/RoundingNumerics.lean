import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.CandidateTail
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Scale

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem first_round (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (rows : Nat)
    (positive : 1 < rows) (mem : RegionName → Nat → Cell Carrier)
    (even : mem "candidate_vaux_forward_partials" 0 = Cell.mk .real zero)
    (odd : mem "candidate_vaux_forward_partials" 1 = Cell.mk .real (scaleWord q)) :
    roundAccum (model rest q) rows 0 mem (fun _ => zero) = (fun i => wideLane q i.1.val) := by
  funext i
  have unused : (model rest q).literal (some .fp32) .real 0 = zero :=
    (literal_zero rest q .real).2
  change add64 zero (widen (narrow (if i.1.val + 0 * 32 < rows ∧ i.1.val + 0 * 32 ≤ 1 then
    (mem "candidate_vaux_forward_partials" (i.1.val + 0*32)).read .real
    else (model rest q).literal (some .fp32) .real 0))) = wideLane q i.1.val
  simp only [Nat.zero_mul, Nat.add_zero, unused]
  by_cases low : i.1.val = 0
  · simp [low, show 0 < rows by omega, even, wideLane, show narrow zero = zero from rfl, zero_widen_zero]
  · by_cases high : i.1.val = 1
    · simp [high, positive, odd, wideLane, show narrow (scaleWord q) = scaleWord q from rfl, zero_widen_scale q law]
    · have masked : ¬ i.1.val ≤ 1 := by omega
      simp [high, masked, wideLane, show narrow zero = zero from rfl, zero_widen_zero]

theorem later_round (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (rows cur : Nat)
    (after : 1 ≤ cur) (mem : RegionName → Nat → Cell Carrier) :
    roundAccum (model rest q) rows cur mem (fun i => wideLane q i.1.val) =
      (fun i => wideLane q i.1.val) := by
  funext i
  have hidden : ¬ i.1.val + cur * 32 ≤ 1 := by omega
  change add64 (wideLane q i.1.val) (widen (narrow (if i.1.val + cur * 32 < rows ∧ i.1.val + cur * 32 ≤ 1 then
    (mem "candidate_vaux_forward_partials" (i.1.val + cur*32)).read .real
    else (model rest q).literal (some .fp32) .real 0))) = _
  simp only [hidden, and_false, ↓reduceIte, (literal_zero rest q .real).2]
  exact wideLane_tail q law i.1.val

theorem later_rounds (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (rows cur stop : Nat)
    (after : 1 ≤ cur) (mem : RegionName → Nat → Cell Carrier) :
    roundFold (model rest q) rows cur stop mem (fun i => wideLane q i.1.val) =
      (fun i => wideLane q i.1.val) := by
  rw [roundFold.eq_1]
  by_cases inside : cur < stop
  · rw [if_pos inside, later_round rest q law rows cur after mem]
    exact later_rounds rest q law rows (cur+1) stop (by omega) mem
  · rw [if_neg inside]
termination_by stop-cur
decreasing_by omega

theorem final_word (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (rows steps : Nat)
    (positive : 1 < rows) (runs : 0 < steps) (mem : RegionName → Nat → Cell Carrier)
    (even : mem "candidate_vaux_forward_partials" 0 = Cell.mk .real zero)
    (odd : mem "candidate_vaux_forward_partials" 1 = Cell.mk .real (scaleWord q)) :
    candidateScalar (model rest q)
      (roundFold (model rest q) rows 0 steps mem (fun _ => (model rest q).literal none .real 0)) =
        scaleWord q := by
  rw [(literal_zero rest q .real).1, roundFold.eq_1, if_pos runs,
    first_round rest q law rows positive mem even odd, later_rounds rest q law rows 1 steps (by decide) mem]
  change narrow (narrow (narrow ((List.finRange 32).foldl
    (fun acc i => add none acc (wideLane q i.val)) zero))) = _
  rw [wideLane_sum q law, law.widenNarrow]
  rfl

#axiomsClean first_round
#axiomsClean later_round
#axiomsClean later_rounds
#axiomsClean final_word
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
