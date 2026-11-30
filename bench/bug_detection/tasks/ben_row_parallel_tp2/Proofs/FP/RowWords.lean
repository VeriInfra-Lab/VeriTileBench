import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Numerics
namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Word
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

abbrev Carrier := VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.Carrier

def termNat (k : Nat) : FP.Value .fp32 :=
  if k=0 then productWord else if k=1024 then FP.cast .fp32 .ieeeValue biasWord else FP.Value.zero .fp32

def totalWord : FP.Value .fp32 :=
  (List.range 2048).foldl (fun a k=>FP.add .ieeeValue a (termNat k)) (FP.Value.zero .fp32)

theorem fold_fin_nat {α : Type} (n : Nat) (f : α → Nat → α) (seed : α) :
    (List.finRange n).foldl (fun a k=>f a k.val) seed=(List.range n).foldl f seed := by
  have h := List.foldl_map (f:=fun k : Fin n=>k.val) (g:=f) (l:=List.finRange n) (init:=seed)
  rw [List.map_coe_finRange_eq_range] at h
  exact h.symm

theorem add_product_bias : FP.add .ieeeValue productWord (FP.cast .fp32 .ieeeValue biasWord)=biasedWord := by
  rw [FP.ScalarOpsLaws.add_comm]
  exact seed_exact

theorem first_half : (List.range 1024).foldl (fun a k=>FP.add .ieeeValue a (termNat k)) (FP.Value.zero .fp32)=productWord := by
  rw [List.range_succ_eq_map,List.foldl_cons]
  change ((List.range 1023).map Nat.succ).foldl (fun a k=>FP.add .ieeeValue a (termNat k))
    (FP.add .ieeeValue (FP.Value.zero .fp32) productWord)=productWord
  rw [add_product_zero]
  apply fold_fixed
  intro k member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp hj
  have second : j+1≠1024 := by omega
  simp [termNat,second,add_zero_product]

theorem second_half : ((List.range 1024).map (fun k=>1024+k)).foldl
    (fun a k=>FP.add .ieeeValue a (termNat k)) productWord=biasedWord := by
  rw [List.range_succ_eq_map,List.map_cons,List.foldl_cons]
  change (((List.range 1023).map Nat.succ).map (fun k=>1024+k)).foldl
    (fun a k=>FP.add .ieeeValue a (termNat k))
    (FP.add .ieeeValue productWord (FP.cast .fp32 .ieeeValue biasWord))=biasedWord
  rw [add_product_bias]
  apply fold_fixed
  intro k member
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
  have first : 1024+l.succ≠0 := by omega
  have second : 1024+l.succ≠1024 := by omega
  simp only [termNat,first,second,↓reduceIte,add_zero_biased]

theorem total_exact : totalWord=biasedWord := by
  unfold totalWord
  change (List.range (1024+1024)).foldl _ _=_
  rw [List.range_add,List.foldl_append,first_half]
  exact second_half

#axiomsClean fold_fin_nat
#axiomsClean add_product_bias
#axiomsClean first_half
#axiomsClean second_half
#axiomsClean total_exact
end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Word
