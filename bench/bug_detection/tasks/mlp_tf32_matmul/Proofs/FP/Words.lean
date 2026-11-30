import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Model
import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def xWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f800800
def oneWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f800000
def resultWord (rounded : Bool) : FP.Value .fp32 := if rounded then oneWord else xWord

theorem quantize_x : quantize xWord=oneWord := by decide +kernel
theorem quantize_one : quantize oneWord=oneWord := by decide +kernel
theorem quantize_zero : quantize (FP.Value.zero .fp32)=FP.Value.zero .fp32 := by decide +kernel
theorem product_x : FP.mul .ieeeValue xWord oneWord=xWord := by decide +kernel
theorem product_one : FP.mul .ieeeValue oneWord oneWord=oneWord := by decide +kernel
theorem product_zero : FP.mul .ieeeValue (FP.Value.zero .fp32) (FP.Value.zero .fp32)=FP.Value.zero .fp32 := by decide +kernel
theorem x_zero : FP.add .ieeeValue xWord (FP.Value.zero .fp32)=xWord := by decide +kernel
theorem one_zero : FP.add .ieeeValue oneWord (FP.Value.zero .fp32)=oneWord := by decide +kernel
theorem zero_x : FP.add .ieeeValue (FP.Value.zero .fp32) xWord=xWord := by decide +kernel
theorem zero_one : FP.add .ieeeValue (FP.Value.zero .fp32) oneWord=oneWord := by decide +kernel

def xRaw (k : Nat) : FP.Value .fp32 := if k=0 then xWord else FP.Value.zero .fp32
def wRaw (k : Nat) : FP.Value .fp32 := if k=0 then oneWord else FP.Value.zero .fp32

theorem product_at (rounded : Bool) (k : Nat) :
    FP.mul .ieeeValue (operand rounded (xRaw k)) (operand rounded (wRaw k))=
      if k=0 then resultWord rounded else FP.Value.zero .fp32 := by
  cases rounded <;> by_cases first : k=0
  all_goals simp [xRaw,wRaw,resultWord,operand,first,quantize_x,quantize_one,quantize_zero,
    product_x,product_one,product_zero]

def wordDot (rounded : Bool) (width : Nat) (a b : Fin width → FP.Value .fp32) : FP.Value .fp32 :=
  (List.finRange width).foldl (fun acc k=>FP.add .ieeeValue acc
    (FP.mul .ieeeValue (operand rounded (a k)) (operand rounded (b k)))) (FP.Value.zero .fp32)

theorem dot_words (rounded : Bool) (width : Nat) :
    wordDot rounded (width+1) (fun k=>xRaw k.val) (fun k=>wRaw k.val)=resultWord rounded := by
  simp only [wordDot,product_at]
  rw [List.finRange_succ_eq_map width,List.foldl_cons]
  change ((List.finRange width).map Fin.succ).foldl
    (fun a k=>FP.add .ieeeValue a (if k.val=0 then resultWord rounded else FP.Value.zero .fp32))
    (FP.add .ieeeValue (FP.Value.zero .fp32) (resultWord rounded))=resultWord rounded
  have start : FP.add .ieeeValue (FP.Value.zero .fp32) (resultWord rounded)=resultWord rounded := by
    cases rounded <;> simp only [resultWord,Bool.false_eq_true,↓reduceIte,zero_x,zero_one]
  rw [start]
  apply VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.fold_fixed
  intro k member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  have nonzero : j.succ.val≠0 := by simp
  simp only [nonzero,↓reduceIte]
  cases rounded <;> simp only [resultWord,Bool.false_eq_true,↓reduceIte,x_zero,one_zero]

theorem ordered_words (rounded : Bool) {rows cols width : Nat}
    (a : Values Carrier .real [rows,width]) (b : Values Carrier .real [width,cols])
    (row : Fin rows) (col : Fin cols) (x w : Fin width → FP.Value .fp32)
    (left : ∀ k,a (row,k,PUnit.unit)=value32 (x k))
    (right : ∀ k,b (k,col,PUnit.unit)=value32 (w k)) :
    values rounded [] a b (row,col,PUnit.unit)=value32 (wordDot rounded width x w) := by
  simp only [values,left,right,value32,wordDot]
  rfl

#axiomsClean quantize_x
#axiomsClean quantize_one
#axiomsClean quantize_zero
#axiomsClean product_x
#axiomsClean product_one
#axiomsClean product_zero
#axiomsClean x_zero
#axiomsClean one_zero
#axiomsClean zero_x
#axiomsClean zero_one
#axiomsClean product_at
#axiomsClean dot_words
#axiomsClean ordered_words
end
end VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
