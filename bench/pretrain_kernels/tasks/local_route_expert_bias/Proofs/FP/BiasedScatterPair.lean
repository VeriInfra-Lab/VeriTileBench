import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedScatterExecution
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7400000

attribute [local irreducible] biasedScatterStore

theorem biasedScatter_executes {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (b : RegionName→Nat) (s : State α) (hi : 32768≤b d.sortedIndex) (hg : 1536≤b d.weighted)
    (write : n≤b d.scattered) (indices : SortIndex) (g : Gradient α)
    (idx : ∀ i : Fin 32768, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 1536, (s.mem d.weighted i.val).read .real=g i) :
    ∃ t, Trace M b (biasedScatterWidth n d).surfaceBody s t ∧ Frames [(d.scattered,n)] s t ∧
      ∀ i : Fin n, t.mem d.scattered i.val=
        Cell.mk .real (M.cast (some .fp32) .real .real (computeScatter n M indices g 6 (i,PUnit.unit))) := by
  let setup := biasedScatterSetup n M d s
  have ready : BiasedScatterReady n setup.val (computeScatter n M indices g 0) :=
    biasedScatter_setup_ready n M d s
  have first : Trace M b (biasedScatterHead n d) s setup.val :=
    ⟨setup.property,biasedScatter_setup_safe n M d s b⟩
  have initMem : setup.val.mem=s.mem := rfl
  obtain ⟨mid,ran,safe,reg,mem⟩ := biasedScatter_range n M d b hi hg indices g 0 (by decide)
    setup.val ready (by rw [initMem]; exact idx) (by rw [initMem]; exact grad)
  let final := biasedScatterStore n M d mid (computeScatter n M indices g 6) reg
  have last : Trace M b (biasedScatterTail n d) mid final.val :=
    ⟨final.property,biasedScatter_store_safe n M d mid _ reg b write⟩
  refine ⟨final.val,?_,?_,fun i=>biasedScatter_store_cell n M d mid _ reg i⟩
  · rw [biasedScatter_split]
    exact (first.concat (Trace.rangeStmt ran safe)).concat last
  · intro r i out
    exact (biasedScatter_store_frame n M d mid _ reg r i (out (d.scattered,n) (by simp))).trans
      (congrFun (congrFun (mem.trans initMem) r) i)


theorem biasedScatter_pair {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (picked : Agree 32768 s t d.sortedIndex e.sortedIndex)
    (weights : Agree 1536 s t d.weighted e.weighted) :
    Nonempty (SharedWrite (model rest eq lt) b (biasedScattered d).surfaceBody (biasedScattered e).surfaceBody
      d.scattered e.scattered 32768 s t) := by
  simp only [biasedScatter_code]
  let M := model rest eq lt
  let indices : SortIndex := fun i=>(s.mem d.sortedIndex i.val).read .int
  let grad : Gradient α := fun i=>(s.mem d.weighted i.val).read .real
  obtain ⟨u,ur,uf,uw⟩ := biasedScatter_executes 32768 M d b s (lb .sortedIndex (by decide)) (lb .weighted (by decide)) (lb .scattered (by decide))
    indices grad (fun _=>rfl) (fun _=>rfl)
  obtain ⟨v,vr,vf,vw⟩ := biasedScatter_executes 32768 M e b t (rb .sortedIndex (by decide)) (rb .weighted (by decide)) (rb .scattered (by decide))
    indices grad (fun i=>congrArg (Cell.read .int) (picked i).symm)
    (fun i=>congrArg (Cell.read .real) (weights i).symm)
  exact ⟨⟨u,v,ur,vr,uf,vf,fun i=>(uw i).trans (vw i).symm⟩⟩

#axiomsClean biasedScatter_executes
#axiomsClean biasedScatter_pair

end
end VeriTile.Triton.FP.RouterScratch
