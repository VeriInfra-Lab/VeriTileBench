import bench.bug_detection.tasks.moe__s16.Proofs.FP.Score
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile half32 stableBest routeWord routing_best routing_top)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def remainingWords (tokens slot : Nat) : Values Carrier .real [tokens,128] :=
  fun i=>value32 (routeWord slot i.2.1)

theorem exact_indexed (tokens : Nat) (rest : Algebra Carrier) (precision : Option ComputeDType)
    (slot : Nat) (inside : slot<6) :
    (profile rest).indexedMax precision .real (shape:=[tokens,128]) 1 (remainingWords tokens slot)=
      some (fun _=>value32 half32,fun _=>slot) := by
  let best := stableBest (by decide) (routeWord slot)
  have index : best.val=slot := routing_best slot inside
  have selected : routeWord slot best=half32 := by
    unfold routeWord
    rw [index,if_neg (Nat.lt_irrefl _)]
  change some ((fun _ : TileIndex [tokens]=>value32 (routeWord slot best)),fun _ : TileIndex [tokens]=>best.val)=_
  rw [index, selected]
  rfl

theorem exact_maximum (tokens : Nat) (rest : Algebra Carrier) (precision : Option ComputeDType) (slot : Nat) (inside : slot<6) :
    (profile rest).reduceMax precision (shape:=[tokens,128]) 1 Bool.false (remainingWords tokens slot)=
      fun _=>value32 half32 := by
  funext j
  change value32 ((List.finRange 128).foldl
    (fun a i=>FP.MaximumExact.maximumValue a (routeWord slot i)) inf32)=_
  exact congrArg value32 (routing_top slot inside)

theorem remove_selected (slot : Nat) (j : Fin 128) :
    (if j.val=slot then inf32 else routeWord slot j)=routeWord (slot+1) j := by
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
end VeriTile.Triton.FP.MoEPacked
