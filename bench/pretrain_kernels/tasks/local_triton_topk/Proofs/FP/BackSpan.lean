import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.BackwardExecution
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7400000
set_option linter.unusedSimpArgs false

attribute [local irreducible] scatterStore

theorem scatter_executes {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (b : RegionName→Nat) (s : State α) (hi : 1048576≤b d.sortedIndex) (hg : 2048≤b "input1")
    (write : n≤b d.scattered) (indices : SortIndex) (g : Gradient α)
    (idx : ∀ i : Fin 1048576, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 2048, (s.mem "input1" i.val).read .bf16=g i) :
    ∃ t, Trace M b (backwardScatterWidth n d).surfaceBody s t ∧ Frames [(d.scattered,n)] s t ∧
      ∀ i : Fin n, t.mem d.scattered i.val=
        Cell.mk .bf16 (M.cast none .bf16 .bf16 (computeScatter n M indices g 8 (i,PUnit.unit))) := by
  let setup := scatterSetup n M d s
  have ready : ScatterReady n setup.val (computeScatter n M indices g 0) :=
    scatter_setup_ready n M d s
  have first : Trace M b (scatterHead n d) s setup.val :=
    ⟨setup.property,scatter_setup_safe n M d s b⟩
  have initMem : setup.val.mem=s.mem := rfl
  obtain ⟨mid,ran,safe,reg,mem⟩ := scatter_range n M d b hi hg indices g 0 (by decide)
    setup.val ready (by rw [initMem]; exact idx) (by rw [initMem]; exact grad)
  let final := scatterStore n M d mid (computeScatter n M indices g 8) reg
  have last : Trace M b (scatterTail n d) mid final.val :=
    ⟨final.property,scatter_store_safe n M d mid _ reg b write⟩
  refine ⟨final.val,?_,?_,fun i=>scatter_store_cell n M d mid _ reg i⟩
  · rw [scatter_split]
    exact (first.concat (Trace.rangeStmt ran safe)).concat last
  · intro r i out
    exact (scatter_store_frame n M d mid _ reg r i (out (d.scattered,n) (by simp))).trans
      (congrFun (congrFun (mem.trans initMem) r) i)

theorem scatter_pair {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (l r : Scratch)
    (b : RegionName→Nat) (s t : State α) (hli : 1048576≤b l.sortedIndex)
    (hri : 1048576≤b r.sortedIndex) (hg : 2048≤b "input1")
    (hl : n≤b l.scattered) (hr : n≤b r.scattered)
    (agreeIndex : Agree 1048576 s t l.sortedIndex r.sortedIndex)
    (agreeGrad : Agree 2048 s t "input1" "input1") :
    ∃ u v, Trace M b (backwardScatterWidth n l).surfaceBody s u ∧
      Trace M b (backwardScatterWidth n r).surfaceBody t v ∧
      Frames [(l.scattered,n)] s u ∧ Frames [(r.scattered,n)] t v ∧
      Agree n u v l.scattered r.scattered := by
  let indices : SortIndex := fun i=>(s.mem l.sortedIndex i.val).read .int
  let grad : Gradient α := fun i=>(s.mem "input1" i.val).read .bf16
  obtain ⟨u,ur,uf,uo⟩ := scatter_executes n M l b s hli hg hl indices grad (fun _=>rfl) (fun _=>rfl)
  obtain ⟨v,vr,vf,vo⟩ := scatter_executes n M r b t hri hg hr indices grad
    (fun i=>congrArg (Cell.read .int) (agreeIndex i).symm)
    (fun i=>congrArg (Cell.read .bf16) (agreeGrad i).symm)
  exact ⟨u,v,ur,vr,uf,vf,fun i=>(uo i).trans (vo i).symm⟩

#axiomsClean scatter_executes
#axiomsClean scatter_pair
end
end VeriTile.Triton.FP.StableTopKScratch
