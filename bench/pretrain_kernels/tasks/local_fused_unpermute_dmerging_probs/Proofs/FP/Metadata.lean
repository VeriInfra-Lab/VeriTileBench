import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
open VeriTile Triton
open VeriTile.Triton.FP.PermutePair (Word store32)
open scoped BigOperators
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

/-- Decode finite FP32 scores to the real-valued metadata view. -/
def decodeScore (w : Word) : ℝ := (w.f32.toRat?.getD 0 : ℝ)

theorem sample_score (i : Fin 256) (j : Fin 128) :
    IO.parameter0Equiv (fun k : Fin 32768=>decodeScore (FPWitness.vals (0 : Fin 3) (k, PUnit.unit))) i j=0 := by
  have zero : ((FP.Value.zero .fp32).toRat?.getD 0 : ℚ)=0 := by decide +kernel
  simp [IO.parameter0Equiv,IO.matrixEquiv,FPWitness.vals,decodeScore,store32,zero]

private theorem stable_first (i : Fin 6) :
    (((List.finRange 128).mergeSort (fun a b=>decide (a.val≤b.val))).getD (i.val%6) 0).val = i.val := by
  have sorted : (List.finRange 128).Pairwise (fun i j=>decide (i.val≤j.val)=Bool.true) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj order
    simp [List.getElem_finRange]
    omega
  have h : i.val < (List.finRange 128).length := by simp; omega
  rw [List.mergeSort_of_pairwise sorted, Nat.mod_eq_of_lt i.isLt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  simp


private theorem selected (e : Fin 128) :
    (List.finRange 6).foldl
      (fun (keep : Bool) (lane : Fin 6)=>
        if (lane.val : Int)=(e.val : Int) then Bool.true else keep) Bool.false =
      decide (e.val<6) := by
  fin_cases e <;> decide +kernel

attribute [local irreducible] List.finRange List.foldl

private theorem address_selected (i : Fin 32768) :
    (((i.val%32768)/256)%128)<6 ↔ i.val<1536 := by
  have hi := i.isLt
  omega

private theorem selected_count :
    (∑ i : Fin 32768, if i.val<1536 then (1:Int) else 0)=1536 := by
  change (∑ i : Fin (1536+31232), if i.val<1536 then (1:Int) else 0)=1536
  rw [Fin.sum_univ_add]
  have left (i : Fin 1536) : (i.castAdd 31232).val<1536 := i.isLt
  have right (i : Fin 31232) : ¬(i.natAdd 1536).val<1536 := by simp
  simp [left,right]

theorem metadata : IO.FP.metadataAdmissible decodeScore FPWitness.vals := by
  unfold IO.FP.metadataAdmissible
  dsimp only
  simp only [sample_score,gt_iff_lt,lt_self_iff_false,eq_self_iff_true,true_and,false_or]
  simp only [stable_first,Int.add_zero,Int.ediv_one,Int.mul_one]
  simp only [Nat.mod_mod]
  rw [←selected_count]
  apply Finset.sum_congr rfl
  intro i _
  let j : Fin 128 := ⟨((i.val%32768)/256)%128,Nat.mod_lt _ (by decide)⟩
  change (if (List.finRange 6).foldl (fun (keep : Bool) (lane : Fin 6)=>
    if (lane.val : Int)=(j.val : Int) then Bool.true else keep) Bool.false=Bool.true
    then (1 : Int) else 0) = (if i.val<1536 then 1 else 0)
  rw [selected j]
  have address : j.val<6 ↔ i.val<1536 := address_selected i
  simp only [decide_eq_true_eq,address]


#axiomsClean metadata
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
