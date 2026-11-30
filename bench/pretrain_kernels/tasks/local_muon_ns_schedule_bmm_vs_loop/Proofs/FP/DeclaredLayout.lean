import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.IO
import bench.pretrain_kernels.tasks.local_muon_syrk_gram.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.DeclaredLayout

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Outside)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxHeartbeats 11500000
set_option maxRecDepth 21000

abbrev interface := IO.FP.io Carrier

def scratchWindows : List (RegionName × Nat) :=
  List.ofFn fun k : Fin IO.core.nScr => (IO.core.sbuf k, IO.core.sarity k)

def writable : List (RegionName × Nat) := ("out",131072) :: scratchWindows

def available : List (RegionName × Nat) := ("parameter0",131072) :: ("input0",131072) :: writable

private theorem capacity_of_indices {n capacity : Nat} (fit : ∀ i : Fin n, i.val < capacity) :
    n ≤ capacity := by
  by_contra bad
  exact (Nat.lt_irrefl capacity) (fit ⟨capacity, by omega⟩)

private theorem outside_of_indices {n address : Nat} (region buffer : RegionName)
    (outside : ∀ i : Fin n, region ≠ buffer ∨ address ≠ i.val) :
    region ≠ buffer ∨ n ≤ address := by
  by_cases same : region = buffer
  · right
    by_contra bad
    exact (outside ⟨address, by omega⟩).elim (fun h => h same) (fun h => h rfl)
  · exact Or.inl same

private theorem transport_capacity (b : RegionName → Nat) {p q : IOChannel}
    (h : p = q) (i : TileIndex q.shape)
    (within : TileShape.linearIndex p.shape (h.symm ▸ i) < b p.buf) :
    TileShape.linearIndex q.shape i < b q.buf := by
  cases h
  exact within

private theorem slotBound (b : RegionName → Nat) (vals : interface.Inputs)
    (valid : interface.InBounds b vals) (k : Fin IO.core.nScr) :
    IO.core.sarity k ≤ b (IO.core.sbuf k) := by
  apply capacity_of_indices
  intro i
  have length : interface.scratch.length = IO.core.nScr := by
    change (List.ofFn (fun j : Fin IO.core.nScr =>
      ({dtype:=IO.FP.scratchStorage j, shape:=[IO.core.sarity j], buf:=IO.core.sbuf j} : IOChannel))).length = _
    exact List.length_ofFn
  let slot : Fin interface.scratch.length := Fin.cast length.symm k
  have h : interface.scratch[slot] =
      ({dtype:=IO.FP.scratchStorage k,shape:=[IO.core.sarity k],buf:=IO.core.sbuf k} : IOChannel) := by
    change (List.ofFn _)[slot.val] = _
    simp only [List.getElem_ofFn]
    rfl
  let lane : TileIndex interface.scratch[slot].shape := h.symm ▸ (i,PUnit.unit)
  have within := valid.2.2.2 slot lane trivial
  change TileShape.linearIndex interface.scratch[slot].shape lane < b interface.scratch[slot].buf at within
  have typed := transport_capacity b h (i,PUnit.unit) within
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using typed

theorem capacity (b : RegionName → Nat) (vals : interface.Inputs) (valid : interface.InBounds b vals) :
    ∀ port ∈ available, port.2 ≤ b port.1 := by
  intro port present
  rcases List.mem_cons.mp present with parameter | rest
  · subst port
    apply capacity_of_indices
    intro i
    have within : TileShape.linearIndex [131072] (i,PUnit.unit) < b "parameter0" :=
      valid.2.1 (0 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using within
  rcases List.mem_cons.mp rest with gradient | rest
  · subst port
    apply capacity_of_indices
    intro i
    have within : TileShape.linearIndex [131072] (i,PUnit.unit) < b "input0" :=
      valid.2.1 (1 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using within
  rcases List.mem_cons.mp rest with output | scratch
  · subst port
    apply capacity_of_indices
    intro i
    have within : TileShape.linearIndex [131072] (i,PUnit.unit) < b "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using within
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp scratch
  exact slotBound b vals valid k

theorem outside (vals : interface.Inputs) (region : RegionName) (address : Nat)
    (safe : interface.Outside vals region address) : Outside writable region address := by
  intro port present
  rcases List.mem_cons.mp present with output | scratch
  · subst port
    apply outside_of_indices
    intro i
    have miss : region ≠ "out" ∨ address ≠ TileShape.linearIndex [131072] (i,PUnit.unit) :=
      safe.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using miss
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp scratch
  apply outside_of_indices
  intro i
  have length : interface.scratch.length = IO.core.nScr := by
    change (List.ofFn (fun j : Fin IO.core.nScr =>
      ({dtype:=IO.FP.scratchStorage j, shape:=[IO.core.sarity j], buf:=IO.core.sbuf j} : IOChannel))).length = _
    exact List.length_ofFn
  let slot : Fin interface.scratch.length := Fin.cast length.symm k
  have h : interface.scratch[slot] =
      ({dtype:=IO.FP.scratchStorage k,shape:=[IO.core.sarity k],buf:=IO.core.sbuf k} : IOChannel) := by
    change (List.ofFn _)[slot.val] = _
    simp only [List.getElem_ofFn]
    rfl
  let lane : TileIndex interface.scratch[slot].shape := h.symm ▸ (i,PUnit.unit)
  have miss := safe.2 slot lane trivial
  change region ≠ interface.scratch[slot].buf ∨
    address ≠ TileShape.linearIndex interface.scratch[slot].shape lane at miss
  dsimp only [lane] at miss
  generalize (interface.scratch[slot]) = term at h miss
  subst term
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using miss

#axiomsClean capacity
#axiomsClean outside

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.DeclaredLayout
