import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedValueCommit
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7400000


theorem biasedValue_sorted {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (hclean : 32768≤b d.clean) (hstore : 32768≤b d.sortedValue)
    (s : State α) (data : Clean α) (cells : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace (model rest eq lt) b (biasedSortedValue d).surfaceBody s t ∧
      Frames [(d.sortedValue,32768)] s t ∧
      ∀ i : Fin 32768, t.mem d.sortedValue i.val=Cell.mk .real (biasedValueStored (model rest eq lt) data (computeCut (selectedRanks (computeRank eq lt data 128)) 128) i) := by
  let M := model rest eq lt
  let count := computeCut (selectedRanks (computeRank eq lt data 128)) 128
  obtain ⟨mid,ran,ready,mem⟩ := biasedValue_selects rest eq lt d s b hclean data cells
  have h : TailReady 32768 biasedValueRanks biasedValueCuts mid count := ⟨ready.z,ready.count⟩
  have normalized (i : Fin 32768) : (mid.mem d.clean i.val).read .real=data i := by
    rw [mem]
    exact cells i
  obtain ⟨u,published,frame,words⟩ := biasedValue_publish 32768 M d mid count h b hclean hstore (load_identity rest eq lt) data normalized
  refine ⟨u,?_,?_,words⟩
  · rw [biasedValue_code,biasedValue_tail_code]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

theorem biasedValueSort_pair {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (words : Agree 32768 s t d.clean e.clean) :
    Nonempty (SharedWrite (model rest eq lt) b (biasedSortedValue d).surfaceBody
      (biasedSortedValue e).surfaceBody d.sortedValue e.sortedValue 32768 s t) := by
  let data : Clean α := fun i=>(s.mem d.clean i.val).read .real
  obtain ⟨u,ur,uf,uw⟩ := biasedValue_sorted rest eq lt d b (lb .clean (by decide)) (lb .sortedValue (by decide)) s data (fun _=>rfl)
  obtain ⟨v,vr,vf,vw⟩ := biasedValue_sorted rest eq lt e b (rb .clean (by decide)) (rb .sortedValue (by decide)) t data
    (fun i=>congrArg (Cell.read .real) (words i).symm)
  exact ⟨⟨u,v,ur,vr,uf,vf,fun i=>(uw i).trans (vw i).symm⟩⟩

#axiomsClean biasedValue_sorted
#axiomsClean biasedValueSort_pair

end
end VeriTile.Triton.FP.RouterScratch
