import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.RowsNumerics
import Mathlib.Tactic

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def scaleWord (q : Rat) : Carrier := .word32 (FP.round .fp32 .ieeeValue q)
def widen (x : Carrier) : Carrier := .wide (wideWord x)
def narrow (x : Carrier) : Carrier := .word32 (narrowWord x)

structure ScaleLaw (q : Rat) : Prop where
  nonzeroReal : (q : ℝ) ≠ 0
  scaleZero : mul32 zero (scaleWord q) = zero
  scaleOne : mul32 one (scaleWord q) = scaleWord q
  widenNarrow : narrow (widen (scaleWord q)) = scaleWord q
  zeroAddScale : add64 (widen zero) (widen (scaleWord q)) = widen (scaleWord q)
  scaleAddZero : add64 (widen (scaleWord q)) (widen zero) = widen (scaleWord q)
  nonzeroWord : scaleWord q ≠ zero

theorem widen_zero_stable : add64 (widen zero) (widen zero) = widen zero := by decide +kernel
theorem zero_widen_zero : add64 zero (widen zero) = widen zero := by decide +kernel
theorem zero_widen_scale (q : Rat) (h : ScaleLaw q) :
    add64 zero (widen (scaleWord q)) = widen (scaleWord q) :=
  h.zeroAddScale

def wideLane (q : Rat) (i : Nat) : Carrier :=
  if i = 1 then widen (scaleWord q) else widen zero

theorem wideLane_tail (q : Rat) (h : ScaleLaw q) (i : Nat) :
    add64 (wideLane q i) (widen zero) = wideLane q i := by
  by_cases hi : i = 1
  · simpa [wideLane, hi] using h.scaleAddZero
  · simpa [wideLane, hi] using widen_zero_stable

theorem wideLane_sum (q : Rat) (h : ScaleLaw q) :
    (List.finRange 32).foldl (fun acc i => add none acc (wideLane q i.val)) zero =
      widen (scaleWord q) := by
  rw [List.finRange_succ_eq_map 31, List.finRange_succ_eq_map 30, List.map_cons, List.foldl_cons, List.foldl_cons]
  change (((List.finRange 30).map Fin.succ).map Fin.succ).foldl
    (fun acc i => add none acc (wideLane q i.val))
    (add64 (add64 zero (widen zero)) (widen (scaleWord q))) = widen (scaleWord q)
  rw [zero_widen_zero, h.zeroAddScale]
  apply fold_fixed
  intro i member
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  obtain ⟨k, _, hkj⟩ := List.mem_map.mp hj
  rw [← hkj]
  have other : k.succ.succ.val ≠ 1 := by simp
  simp only [wideLane, other, ↓reduceIte]
  exact h.scaleAddZero

#axiomsClean widen_zero_stable
#axiomsClean zero_widen_zero
#axiomsClean zero_widen_scale
#axiomsClean wideLane_tail
#axiomsClean wideLane_sum
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
