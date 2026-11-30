import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.RowWords
namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Word
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def xRaw (k : Nat) : FP.Value .bf16 := if k=0 then xWord else if k=1024 then biasWord else FP.Value.zero .bf16
def wRaw (k : Nat) : FP.Value .bf16 := if k=0 then wWord else if k=1024 then oneWord else FP.Value.zero .bf16

theorem bias_product : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue biasWord)
    (FP.cast .fp32 .ieeeValue oneWord)=FP.cast .fp32 .ieeeValue biasWord := by decide +kernel

theorem product_nat (k : Nat) : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (xRaw k))
    (FP.cast .fp32 .ieeeValue (wRaw k))=termNat k := by
  by_cases first : k=0
  · simp only [xRaw,wRaw,termNat,first,↓reduceIte,product_exact]
  · by_cases second : k=1024
    · subst k
      simp [xRaw,wRaw,termNat,bias_product]
    · simp only [xRaw,wRaw,termNat,first,second,↓reduceIte,zero_product]

def wordDot (n : Nat) (a b : Fin n → FP.Value .bf16) : FP.Value .fp32 :=
  (List.finRange n).foldl (fun acc k=>FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) (FP.Value.zero .fp32)

theorem word_full : wordDot 2048 (fun k=>xRaw k.val) (fun k=>wRaw k.val)=biasedWord := by
  simp only [wordDot,product_nat]
  rw [fold_fin_nat 2048 (fun a k=>FP.add .ieeeValue a (termNat k)) (FP.Value.zero .fp32)]
  exact total_exact

theorem word_first : wordDot 1024 (fun k=>xRaw k.val) (fun k=>wRaw k.val)=productWord := by
  simp only [wordDot,product_nat]
  rw [fold_fin_nat 1024 (fun a k=>FP.add .ieeeValue a (termNat k)) (FP.Value.zero .fp32)]
  exact first_half

theorem zero_bias : FP.add .ieeeValue (FP.Value.zero .fp32) (FP.cast .fp32 .ieeeValue biasWord)=FP.cast .fp32 .ieeeValue biasWord := by decide +kernel
theorem bias_zero : FP.add .ieeeValue (FP.cast .fp32 .ieeeValue biasWord) (FP.Value.zero .fp32)=FP.cast .fp32 .ieeeValue biasWord := by decide +kernel

theorem word_second : wordDot 1024 (fun k=>xRaw (k.val+1024)) (fun k=>wRaw (k.val+1024))=FP.cast .fp32 .ieeeValue biasWord := by
  simp only [wordDot,product_nat]
  rw [List.finRange_succ_eq_map 1023,List.foldl_cons]
  change ((List.finRange 1023).map Fin.succ).foldl
    (fun a k=>FP.add .ieeeValue a (termNat (k.val+1024)))
    (FP.add .ieeeValue (FP.Value.zero .fp32) (FP.cast .fp32 .ieeeValue biasWord))=FP.cast .fp32 .ieeeValue biasWord
  rw [zero_bias]
  apply fold_fixed
  intro k member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  have first : j.val+1+1024≠0 := by omega
  have second : j.val+1+1024≠1024 := by omega
  simp only [termNat,Fin.val_succ,first,second,↓reduceIte,bias_zero]

theorem carrier_fold (rest : Algebra Carrier) {n : Nat} (xs : List (Fin n))
    (a b : Fin n → FP.Value .bf16) (seed : FP.Value .fp32) :
    xs.foldl (fun acc k=>(base rest).binary (some .fp32) .fp32 .add acc
      ((base rest).binary (some .fp32) .fp32 .mul
        ((base rest).cast (some .fp32) .bf16 .fp32 (value16 (a k)))
        ((base rest).cast (some .fp32) .bf16 .fp32 (value16 (b k))))) (value32 seed)=
      value32 (xs.foldl (fun acc k=>FP.add .ieeeValue acc
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) seed) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons k xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have step : (base rest).binary (some .fp32) .fp32 .add (value32 seed)
      ((base rest).binary (some .fp32) .fp32 .mul
        ((base rest).cast (some .fp32) .bf16 .fp32 (value16 (a k)))
        ((base rest).cast (some .fp32) .bf16 .fp32 (value16 (b k))))=
      value32 (FP.add .ieeeValue seed (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) := rfl
    rw [step]
    exact ih _

theorem ordered_words (rest : Algebra Carrier) {rows cols width : Nat}
    (a : Values Carrier .bf16 [rows,width]) (b : Values Carrier .bf16 [width,cols])
    (row : Fin rows) (col : Fin cols) (x w : Fin width → FP.Value .bf16)
    (left : ∀ k,a (row,k,PUnit.unit)=value16 (x k))
    (right : ∀ k,b (k,col,PUnit.unit)=value16 (w k)) :
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (base rest)
      .bf16 .bf16 [] a b (row,col,PUnit.unit)=value32 (wordDot width x w) := by
  simp only [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values,toFloat,left,right,base_zero]
  exact carrier_fold rest _ x w _
#axiomsClean bias_product
#axiomsClean product_nat
#axiomsClean word_full
#axiomsClean word_first
#axiomsClean zero_bias
#axiomsClean bias_zero
#axiomsClean word_second
#axiomsClean carrier_fold
#axiomsClean ordered_words
end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph.Word
