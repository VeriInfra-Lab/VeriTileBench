import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev Gradient α := Fin 1536 → α
abbrev SortIndex := Fin 32768 → Int
abbrev ScatterValues α n := Values α .real [n]

def gradientAddress (z step : Nat) : Nat :=
  ((z/128)%256)*6+step%6

theorem gradient_bound (z step : Nat) : gradientAddress z step<1536 := by
  have hr := Nat.mod_lt (z/128) (by decide : 0 < 256)
  have hc := Nat.mod_lt step (by decide : 0 < 6)
  unfold gradientAddress
  omega

def scatterZero {α : Type} (M : Algebra α) : α :=
  M.literal none .real 0.0

def advanceScatter {α : Type} (n : Nat) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) (acc : ScatterValues α n) : ScatterValues α n :=
  fun i=>
    let z := i.1.val
    let picked := indices ⟨readIndex 128 256 z cur,address_bound z cur⟩
    let value := g ⟨gradientAddress z cur,gradient_bound z cur⟩
    if picked = Int.ofNat (z%128) then value else acc i

def computeScatter {α : Type} (n : Nat) (M : Algebra α) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) : ScatterValues α n :=
  (List.range cur).foldl (fun acc step=>advanceScatter n indices g step acc) (fun _=>scatterZero M)

theorem scatter_succ {α : Type} (n : Nat) (M : Algebra α) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) :
    computeScatter n M indices g (cur+1)=advanceScatter n indices g cur
      (computeScatter n M indices g cur) := by
  simp [computeScatter,List.range_succ,List.foldl_append]

end
end VeriTile.Triton.FP.RouterScratch
