import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def product (x y : FP.Value .bf16) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue x) (FP.cast .fp32 .ieeeValue y)

def dotFold (n : Nat) (init : FP.Value .fp32) (a b : Fin n → FP.Value .bf16) :=
  (List.finRange n).foldl (fun acc k=>FP.add .ieeeValue acc (product (a k) (b k))) init

theorem dotFold_first (n : Nat) (init value : FP.Value .fp32) (a b : Fin (n+1) → FP.Value .bf16)
    (head : FP.add .ieeeValue init (product (a 0) (b 0))=value)
    (suffix : ∀ k : Fin n, FP.add .ieeeValue value (product (a k.succ) (b k.succ))=value) :
    dotFold (n+1) init a b=value := by
  unfold dotFold
  rw [List.finRange_succ,List.foldl_cons,head,List.foldl_map]
  exact fold_fixed _ _ _ (fun i _=>suffix i)

theorem fin_range_append (m n : Nat) :
    List.finRange (m+n) = (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  apply List.ext_getElem
  · simp
  · intro i lhs rhs
    have hm : ((List.finRange m).map (Fin.castAdd n)).length=m := by simp
    rw [List.getElem_append]
    split
    · apply Fin.ext
      simp [Fin.castAdd]
    · apply Fin.ext
      have condition : m ≤ i := by simpa [hm] using ‹¬i<((List.finRange m).map (Fin.castAdd n)).length›
      simp [Fin.natAdd,hm,Nat.add_sub_of_le condition]

theorem dotFold_split (m n : Nat) (init : FP.Value .fp32)
    (a b : Fin (m+n) → FP.Value .bf16) :
    dotFold (m+n) init a b =
      dotFold n (dotFold m init (fun k=>a (k.castAdd n)) (fun k=>b (k.castAdd n)))
        (fun k=>a (k.natAdd m)) (fun k=>b (k.natAdd m)) := by
  simp only [dotFold,fin_range_append m n,List.foldl_append,List.foldl_map]

theorem dot_zeroProduct_right (x : FP.Value .bf16)
    (small : x=weigh gateParameter ∨ x=weigh gateNext ∨ x=weigh upParameter ∨
      x=weigh upNext ∨ x=weigh upstreamParameter ∨ x=zero16) :
    product zero16 x=zero32 := by
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem weight_zero_gate_or_up (gate : Bool) (i : Nat) :
    product zero16 (weigh (if gate then rawGate i else rawUp i))=zero32 := by
  apply dot_zeroProduct_right
  cases gate
  · change weigh (rawUp i) = _ ∨ _
    unfold rawUp
    split
    · simp
    · split
      · simp
      · simp [weights.2.2.2]
  · change weigh (rawGate i) = _ ∨ _
    unfold rawGate
    split
    · simp
    · split
      · simp
      · simp [weights.2.2.2]

#axiomsClean dotFold_first
#axiomsClean dotFold_split
#axiomsClean dot_zeroProduct_right
#axiomsClean weight_zero_gate_or_up
end
end VeriTile.Triton.FP.MLPBackwardDX
