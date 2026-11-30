import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortedPrefix
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ForwardGather
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.BackSpan
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.OutputCopy

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def forwardWrites (d : Scratch) : List Window := prefixWrites d ++ [(d.gathered,2048)] ++ [(("out" : RegionName),256*8)]
def backwardWrites (d : Scratch) : List Window := prefixWrites d ++ [(d.scattered,1048576)] ++ [(("out" : RegionName),256*4096)]

structure ForwardBounds (d : Scratch) (b : RegionName→Nat) : Prop where
  prefixBounds : PrefixBounds d b
  gather : 2048≤b d.gathered
  output : 2048≤b "out"

structure BackwardBounds (d : Scratch) (b : RegionName→Nat) : Prop where
  prefixBounds : PrefixBounds d b
  input1 : 2048≤b "input1"
  scatter : 1048576≤b d.scattered
  output : 1048576≤b "out"

theorem prefix_protect (side : Bool) (r : RegionName)
    (outside : r ∉ (prefixWrites (scratchBindings side)).map Prod.fst) (i : Nat) :
    Outside (prefixWrites (scratchBindings side)) r i := by
  intro w h
  left
  intro equal
  apply outside
  rw [equal]
  exact List.mem_map_of_mem (f:=Prod.fst) h

theorem prefix_input0 (side : Bool) :
    ("input0" : RegionName) ∉ (prefixWrites (scratchBindings side)).map Prod.fst := by
  cases side <;> decide

theorem prefix_input1 (side : Bool) :
    ("input1" : RegionName) ∉ (prefixWrites (scratchBindings side)).map Prod.fst := by
  cases side <;> decide

attribute [local irreducible] gatherRun copyRun

theorem gather_pair {α : Type} [Inhabited α] (M : Algebra α) (d e : Scratch)
    (b : RegionName→Nat) (lb : ForwardBounds d b) (rb : ForwardBounds e b) (s t : State α)
    (input : Agree 1048576 s t "input0" "input0") (indices : Agree 1048576 s t d.sortedIndex e.sortedIndex) :
    ∃ l r, Trace M b (forwardGather d).surfaceBody s l ∧ Trace M b (forwardGather e).surfaceBody t r ∧
      Frames [(d.gathered,2048)] s l ∧ Frames [(e.gathered,2048)] t r ∧
      Agree 2048 l r d.gathered e.gathered := by
  let a := gatherRun 2048 M d s
  let b₁ := gatherRun 2048 M e t
  refine ⟨a.val,b₁.val,?_,?_,?_,?_,gather_agree 2048 M d e s t input indices⟩
  · rw [gather_source]
    exact ⟨a.property,gather_safe 2048 M d s b lb.prefixBounds.input lb.prefixBounds.sortedIndex lb.gather⟩
  · rw [gather_source]
    exact ⟨b₁.property,gather_safe 2048 M e t b rb.prefixBounds.input rb.prefixBounds.sortedIndex rb.gather⟩
  · intro r i out
    exact gather_frame 2048 M d s r i (out (d.gathered,2048) (by simp))
  · intro r i out
    exact gather_frame 2048 M e t r i (out (e.gathered,2048) (by simp))

theorem copy_pair {α : Type} [Inhabited α] (M : Algebra α) (d e : RegionName)
    (b : RegionName→Nat) (width : Nat) (positive : 0<width) (s t : State α)
    (hx : 256*width≤b d) (hy : 256*width≤b e) (bound : 256*width≤b "out")
    (word : Agree (256*width) s t d e) :
    ∃ l r, Trace M b (outputCopy d width).surfaceBody s l ∧ Trace M b (outputCopy e width).surfaceBody t r ∧
      Frames [("out",256*width)] s l ∧ Frames [("out",256*width)] t r ∧
      Agree (256*width) l r "out" "out" := by
  let x := copyRun M d width s
  let y := copyRun M e width t
  refine ⟨x.val,y.val,⟨x.property,copy_safe M d width positive s b hx bound⟩,
    ⟨y.property,copy_safe M e width positive t b hy bound⟩,?_,?_,copy_agree M d e width positive s t word⟩
  · intro r i out
    exact copy_frame M d width s r i (out ("out",256*width) (by simp))
  · intro r i out
    exact copy_frame M e width t r i (out ("out",256*width) (by simp))

abbrev leftScratch := scratchBindings Bool.false
abbrev rightScratch := scratchBindings Bool.true

theorem forward_execution {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (b : RegionName→Nat) (lb : ForwardBounds leftScratch b) (rb : ForwardBounds rightScratch b)
    (initial : State α) :
    ∃ l r, Trace (model rest eq lt) b (forwardBody leftScratch) initial l ∧
      Trace (model rest eq lt) b (forwardBody rightScratch) initial r ∧
      Frames (forwardWrites leftScratch) initial l ∧ Frames (forwardWrites rightScratch) initial r ∧
      Agree 2048 l r "out" "out" := by
  let M := model rest eq lt
  obtain ⟨s,t,ls,rs,lf,rf,same⟩ := paired_prefix rest eq lt leftScratch rightScratch
    (scratch_names Bool.false) (scratch_names Bool.true) b lb.prefixBounds rb.prefixBounds initial initial (fun _=>rfl)
  have v : Agree 1048576 s t "input0" "input0" := by
    intro i
    exact (lf _ i.val (prefix_protect Bool.false _ (prefix_input0 Bool.false) _)).trans
      (rf _ i.val (prefix_protect Bool.true _ (prefix_input0 Bool.true) _)).symm
  obtain ⟨p,q,lp,rp,lpf,rpf,gathered⟩ := gather_pair M leftScratch rightScratch b lb rb s t v same
  obtain ⟨l,r,lr,rr,lrf,rrf,output⟩ :=
    copy_pair M leftScratch.gathered rightScratch.gathered b 8 (by decide) p q lb.gather rb.gather lb.output gathered
  have lFinal : Trace M b (forwardOutput leftScratch).surfaceBody p l := by
    rw [forward_copy_code]
    exact lr
  have rFinal : Trace M b (forwardOutput rightScratch).surfaceBody q r := by
    rw [forward_copy_code]
    exact rr
  exact ⟨l,r,(ls.concat lp).concat lFinal,(rs.concat rp).concat rFinal,
    (lf.append lpf).append lrf,(rf.append rpf).append rrf,output⟩

theorem backward_execution {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (b : RegionName→Nat) (lb : BackwardBounds leftScratch b) (rb : BackwardBounds rightScratch b)
    (initial : State α) :
    ∃ l r, Trace (model rest eq lt) b (backwardBody leftScratch) initial l ∧
      Trace (model rest eq lt) b (backwardBody rightScratch) initial r ∧
      Frames (backwardWrites leftScratch) initial l ∧ Frames (backwardWrites rightScratch) initial r ∧
      Agree 1048576 l r "out" "out" := by
  let M := model rest eq lt
  obtain ⟨s,t,ls,rs,lf,rf,same⟩ := paired_prefix rest eq lt leftScratch rightScratch
    (scratch_names Bool.false) (scratch_names Bool.true) b lb.prefixBounds rb.prefixBounds initial initial (fun _=>rfl)
  have v : Agree 2048 s t "input1" "input1" := by
    intro i
    exact (lf _ i.val (prefix_protect Bool.false _ (prefix_input1 Bool.false) _)).trans
      (rf _ i.val (prefix_protect Bool.true _ (prefix_input1 Bool.true) _)).symm
  obtain ⟨p,q,lp,rp,lpf,rpf,scattered⟩ :=
    scatter_pair 1048576 M leftScratch rightScratch b s t lb.prefixBounds.sortedIndex rb.prefixBounds.sortedIndex
      lb.input1 lb.scatter rb.scatter same v
  obtain ⟨l,r,lr,rr,lrf,rrf,output⟩ :=
    copy_pair M leftScratch.scattered rightScratch.scattered b 4096 (by decide) p q lb.scatter rb.scatter lb.output scattered
  have lMiddle : Trace M b (backwardScatter leftScratch).surfaceBody s p := by
    rw [scatter_code]
    exact lp
  have rMiddle : Trace M b (backwardScatter rightScratch).surfaceBody t q := by
    rw [scatter_code]
    exact rp
  have lFinal : Trace M b (backwardOutput leftScratch).surfaceBody p l := by
    rw [backward_copy_code]
    exact lr
  have rFinal : Trace M b (backwardOutput rightScratch).surfaceBody q r := by
    rw [backward_copy_code]
    exact rr
  exact ⟨l,r,(ls.concat lMiddle).concat lFinal,(rs.concat rMiddle).concat rFinal,
    (lf.append lpf).append lrf,(rf.append rpf).append rrf,output⟩

#axiomsClean forward_execution
#axiomsClean backward_execution
end
end VeriTile.Triton.FP.StableTopKScratch
