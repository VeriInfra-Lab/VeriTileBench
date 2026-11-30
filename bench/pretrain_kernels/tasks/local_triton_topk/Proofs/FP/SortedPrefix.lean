import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortedValues
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortedIndices

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def prefixWrites (d : Scratch) : List Window :=
  firstThreeWrites d ++ [(d.sortedValue,1048576)] ++ [(d.sortedIndex,1048576)]

theorem sort_from_clean {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (access : PrefixBounds d b) (names : PrefixNames d)
    (s : State α) (data : Clean α)
    (cells : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=data i) :
    ∃ t, Trace (model rest eq lt) b ((stage3 d).surfaceBody++(stage4 d).surfaceBody) s t ∧
      Frames [(d.sortedValue,1048576),(d.sortedIndex,1048576)] s t ∧
      ∀ i : Fin 1048576, t.mem d.sortedIndex i.val=Cell.mk .int (sortedCount eq lt data (i,PUnit.unit)) := by
  obtain ⟨mid,valuesRan,valuesFrame,_⟩ := sort_values rest eq lt d b access s data cells
  have input (i : Fin 1048576) : (mid.mem d.clean i.val).read .bf16=data i := by
    rw [valuesFrame d.clean i.val (by
      intro w hw
      simp only [List.mem_singleton] at hw
      subst w
      exact Or.inl names.cleanValue)]
    exact cells i
  obtain ⟨t,indexRan,indexFrame,out⟩ := sort_indices rest eq lt d b access mid data input
  exact ⟨t,valuesRan.concat indexRan,valuesFrame.append indexFrame,out⟩

theorem shared_split (d : Scratch) :
    sharedBody d=firstThree d++((stage3 d).surfaceBody++(stage4 d).surfaceBody) := by
  simp only [sharedBody,firstThree,List.append_assoc]

theorem paired_prefix {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (left right : Scratch) (lNames : PrefixNames left) (rNames : PrefixNames right)
    (b : RegionName→Nat) (lb : PrefixBounds left b) (rb : PrefixBounds right b) (s t : State α)
    (sameInput : Agree 1048576 s t "input0" "input0") :
    ∃ l r, Trace (model rest eq lt) b (sharedBody left) s l ∧
      Trace (model rest eq lt) b (sharedBody right) t r ∧
      Frames (prefixWrites left) s l ∧ Frames (prefixWrites right) t r ∧
      Agree 1048576 l r left.sortedIndex right.sortedIndex := by
  obtain ⟨a,c,ar,cr,af,cf,words⟩ :=
    first_three_pair rest eq lt left right b lb rb lNames rNames s t sameInput
  let data : Clean α := fun i=>(a.mem left.clean i.val).read .bf16
  have rightData (i : Fin 1048576) : (c.mem right.clean i.val).read .bf16=data i :=
    congrArg (Cell.read .bf16) (words i).symm
  obtain ⟨l,lRun,lFrame,lOut⟩ := sort_from_clean rest eq lt left b lb lNames a data (fun _=>rfl)
  obtain ⟨r,rRun,rFrame,rOut⟩ := sort_from_clean rest eq lt right b rb rNames c data rightData
  refine ⟨l,r,?_,?_,?_,?_,fun i=>(lOut i).trans (rOut i).symm⟩
  · rw [shared_split]
    exact ar.concat lRun
  · rw [shared_split]
    exact cr.concat rRun
  · simpa only [prefixWrites,List.append_assoc] using af.append lFrame
  · simpa only [prefixWrites,List.append_assoc] using cf.append rFrame

#axiomsClean paired_prefix

end
end VeriTile.Triton.FP.StableTopKScratch
