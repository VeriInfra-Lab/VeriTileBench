import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Scores

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MoETopKRenorm (stableBest stableIndexedMax RoutingRegisters p32)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

/-- The source masks the selected expert before visiting the next slot. -/
def routeWord (candidate : Bool) (slot : Nat) (col : Fin 128) :=
  if col.val<slot then inf32 else uniformScore candidate

def remainingWords (candidate : Bool) (slot : Nat) : Values Carrier .real [16,128] :=
  fun i=>value32 (routeWord candidate slot i.2.1)

private theorem routing_best (candidate : Bool) (slot : Nat) (inside : slot<6) :
    (stableBest (by decide) (routeWord candidate slot)).val=slot := by
  cases candidate <;> interval_cases slot <;> decide +kernel

private theorem routing_top (candidate : Bool) (slot : Nat) (inside : slot<6) :
    (List.finRange 128).foldl (fun a i=>FP.MaximumExact.maximumValue a (routeWord candidate slot i)) inf32=
      uniformScore candidate := by
  cases candidate <;> interval_cases slot <;> decide +kernel

theorem exact_indexed (rest : Algebra Carrier) (candidate : Bool) (precision : Option ComputeDType)
    (slot : Nat) (inside : slot<6) :
    (model rest).indexedMax precision .real (shape:=[16,128]) 1 (remainingWords candidate slot)=
      some (fun _=>value32 (uniformScore candidate),fun _=>slot) := by
  let best := stableBest (by decide) (routeWord candidate slot)
  have index : best.val=slot := routing_best candidate slot inside
  have selected : routeWord candidate slot best=uniformScore candidate := by
    unfold routeWord
    rw [index,if_neg (Nat.lt_irrefl _)]
  change some ((fun _ : TileIndex [16]=>value32 (routeWord candidate slot best)),fun _ : TileIndex [16]=>best.val)=_
  rw [index,selected] <;> rfl

theorem exact_maximum (rest : Algebra Carrier) (candidate : Bool) (precision : Option ComputeDType) (slot : Nat) (inside : slot<6) :
    (model rest).reduceMax precision (shape:=[16,128]) 1 Bool.false (remainingWords candidate slot)=
      fun _=>value32 (uniformScore candidate) := by
  funext j
  change value32 ((List.finRange 128).foldl
    (fun a i=>FP.MaximumExact.maximumValue a (routeWord candidate slot i)) inf32)=_
  exact congrArg value32 (routing_top candidate slot inside)

theorem remove_selected (candidate : Bool) (slot : Nat) (j : Fin 128) :
    (if j.val=slot then inf32 else routeWord candidate slot j)=routeWord candidate (slot+1) j := by
  by_cases chosen : j.val=slot
  · have masked : j.val<slot+1 := by omega
    simp only [chosen,if_true,routeWord,masked]
    have small : slot<slot+1 := by omega
    simp [small]
  · have same : j.val<slot ↔ j.val<slot+1 := by omega
    simp only [if_neg chosen,routeWord,same]

#axiomsClean exact_indexed
#axiomsClean exact_maximum
#axiomsClean remove_selected
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
