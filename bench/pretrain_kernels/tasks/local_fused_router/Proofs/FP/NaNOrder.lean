import bench.pretrain_kernels.tasks.local_route.Proofs.FP.RankCore
import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Triton.Float.CastExact.SameFormat

namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch (Clean RankTile cleanCell advanceRank computeRank rank_succ)
noncomputable section

abbrev Value32 := FP.Value .fp32
abbrev numberEq := @FP.eq .fp32 .ieeeValue
abbrev numberLt := @FP.lt .fp32 .ieeeValue

def backend (rest : Algebra Value32) := FP.Software.scalarFP32 rest

/-- The source uses the IEEE numerical self-comparison to detect NaNs. -/
def canonicalNaN (x : Value32) := if numberEq x x then x else FP.Value.qNaN .fp32

private theorem canonicalNaN_decode :
    (FP.Value.qNaN .fp32).decode = .nan Bool.false Bool.false 4194304 := by
  decide +kernel

theorem canonicalNaN_class (x : Value32) :
    (canonicalNaN x).decode =
      match x.decode with
      | .nan .. => (FP.Value.qNaN .fp32).decode
      | d => d := by
  cases hx : x.decode <;> simp [canonicalNaN,FP.eq,hx]

theorem nan_order_eq (x y : Value32) :
    numberEq (canonicalNaN x) (canonicalNaN y) = numberEq x y := by
  unfold numberEq FP.eq
  simp only [FP.CastExact.prepare_ieee,canonicalNaN_class]
  cases hx : x.decode <;> cases hy : y.decode <;> simp [canonicalNaN_decode]

theorem nan_order_lt (x y : Value32) :
    numberLt (canonicalNaN x) (canonicalNaN y) = numberLt x y := by
  unfold numberLt FP.lt
  simp only [FP.CastExact.prepare_ieee,canonicalNaN_class]
  cases hx : x.decode <;> cases hy : y.decode <;> simp [canonicalNaN_decode]

theorem step_ranks_unchanged (values : Clean Value32) (i : Nat) (before : RankTile Value32) :
    advanceRank numberEq numberLt (canonicalNaN ∘ values) i before =
      advanceRank numberEq numberLt values i before := by
  funext j
  simp only [advanceRank,cleanCell,Function.comp_apply,nan_order_eq,nan_order_lt]
  rfl

theorem ranks_unchanged (values : Clean Value32) (lanes : Nat) :
    computeRank numberEq numberLt (canonicalNaN ∘ values) lanes =
      computeRank numberEq numberLt values lanes := by
  induction lanes with
  | zero => rfl
  | succ n ih => simp only [rank_succ,ih,step_ranks_unchanged]

#axiomsClean canonicalNaN_class
#axiomsClean nan_order_eq
#axiomsClean nan_order_lt
#axiomsClean ranks_unchanged
end
end VeriTile.Triton.FP.FusedRoute.Exact
