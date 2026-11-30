import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainScatterPair
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateScatterExecution
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainScatterExecution
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7400000

attribute [local irreducible] fusedScatterStore

theorem fusedScatter_executes {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (b : RegionName→Nat) (s : State α) (hi : 32768≤b d.sortedIndex) (hg : 1536≤b d.weighted)
    (write : n≤b d.scattered) (indices : SortIndex) (g : Gradient α)
    (idx : ∀ i : Fin 32768, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 1536, (s.mem d.weighted i.val).read .real=g i) :
    ∃ t, Trace M b (fusedScatterWidth n d).surfaceBody s t ∧ Frames [(d.scattered,n)] s t ∧
      ∀ i : Fin n, t.mem d.scattered i.val=
        Cell.mk .real (M.cast (some .fp32) .real .real (computeScatter n M indices g 6 (i,PUnit.unit))) := by
  let setup := fusedScatterSetup n M d s
  have ready : FusedScatterReady n setup.val (computeScatter n M indices g 0) :=
    fusedScatter_setup_ready n M d s
  have first : Trace M b (fusedScatterHead n d) s setup.val :=
    ⟨setup.property,fusedScatter_setup_safe n M d s b⟩
  have initMem : setup.val.mem=s.mem := rfl
  obtain ⟨mid,ran,safe,reg,mem⟩ := fusedScatter_range n M d b hi hg indices g 0 (by decide)
    setup.val ready (by rw [initMem]; exact idx) (by rw [initMem]; exact grad)
  let final := fusedScatterStore n M d mid (computeScatter n M indices g 6) reg
  have last : Trace M b (fusedScatterTail n d) mid final.val :=
    ⟨final.property,fusedScatter_store_safe n M d mid _ reg b write⟩
  refine ⟨final.val,?_,?_,fun i=>fusedScatter_store_cell n M d mid _ reg i⟩
  · rw [fusedScatter_split]
    exact (first.concat (Trace.rangeStmt ran safe)).concat last
  · intro r i out
    exact (fusedScatter_store_frame n M d mid _ reg r i (out (d.scattered,n) (by simp))).trans
      (congrFun (congrFun (mem.trans initMem) r) i)


theorem mixedScatter_pair {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (picked : Agree 32768 s t d.sortedIndex e.sortedIndex)
    (weights : Agree 1536 s t d.weighted e.weighted) :
    Nonempty (SharedWrite (model rest eq lt) b (plainScattered d).surfaceBody (fusedScattered e).surfaceBody
      d.scattered e.scattered 32768 s t) := by
  simp only [plainScatter_code,fusedScatter_code]
  let M := model rest eq lt
  let indices : SortIndex := fun i=>(s.mem d.sortedIndex i.val).read .int
  let grad : Gradient α := fun i=>(s.mem d.weighted i.val).read .real
  obtain ⟨u,ur,uf,uw⟩ := plainScatter_executes 32768 M d b s (lb .sortedIndex (by decide)) (lb .weighted (by decide)) (lb .scattered (by decide))
    indices grad (fun _=>rfl) (fun _=>rfl)
  obtain ⟨v,vr,vf,vw⟩ := fusedScatter_executes 32768 M e b t (rb .sortedIndex (by decide)) (rb .weighted (by decide)) (rb .scattered (by decide))
    indices grad (fun i=>congrArg (Cell.read .int) (picked i).symm)
    (fun i=>congrArg (Cell.read .real) (weights i).symm)
  exact ⟨⟨u,v,ur,vr,uf,vf,fun i=>(uw i).trans (vw i).symm⟩⟩

#axiomsClean mixedScatter_pair

end
end VeriTile.Triton.FP.RouterScratch
