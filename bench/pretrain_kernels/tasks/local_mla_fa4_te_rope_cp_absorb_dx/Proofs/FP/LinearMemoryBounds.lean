import VeriTile.Triton.Float.ProgramIO
import VeriTile.Triton.Core.Reshape
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.Structural.ProgramIO

open VeriTile Triton

def regionsFromList (regions : List RegionName) : Fin regions.length → RegionName :=
  match regions with
  | [] => Fin.elim0
  | first :: rest => Fin.cases first (regionsFromList rest)

theorem ofFn_regionsFromList (regions : List RegionName) :
    List.ofFn (regionsFromList regions) = regions := by
  induction regions with
  | nil => exact List.ofFn_zero
  | cons first rest ih =>
    change List.ofFn (fun i : Fin (rest.length + 1) =>
      Fin.cases first (regionsFromList rest) i) = first :: rest
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, ih]

def linearPorts {α β : Type} (io : ProgramIO α β) : List IOChannel :=
  io.inputs ++ (io.outputs ++ io.scratch)

def portCapacity (ports : List IOChannel) : Nat :=
  ports.foldr (fun port cap => max port.shape.product cap) 0

theorem portCapacity_ge {ports : List IOChannel} {port : IOChannel}
    (item : port ∈ ports) : port.shape.product ≤ portCapacity ports := by
  induction ports with
  | nil => cases item
  | cons first tail ih =>
    simp only [List.mem_cons] at item
    rcases item with equal | later
    · subst port
      exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

def linearBounds {α β : Type} (io : ProgramIO α β) (r : RegionName) : Nat :=
  if r ∈ io.buffers then portCapacity (linearPorts io) else 0

private theorem linearPortBound {α β : Type} (io : ProgramIO α β)
    (declared : (linearPorts io).map IOChannel.buf = io.buffers)
    (port : IOChannel) (selected : port ∈ linearPorts io) (index : TileIndex port.shape) :
    TileShape.linearIndex port.shape index < linearBounds io port.buf := by
  have member : port.buf ∈ io.buffers := by
    rw [←declared]
    exact List.mem_map.mpr ⟨port, selected, rfl⟩
  rw [linearBounds, if_pos member]
  exact (TileShape.linearIndex_lt _ index).trans_le (portCapacity_ge selected)

theorem linear_io_bound {α β : Type} (io : ProgramIO α β) (vals : io.Inputs)
    (declared : (linearPorts io).map IOChannel.buf = io.buffers)
    (input : ∀ i j, io.read i vals j = TileShape.linearIndex _ j)
    (output : ∀ o j, io.write o vals j = TileShape.linearIndex _ j)
    (scratch : ∀ k j, io.scratchWrite k vals j = TileShape.linearIndex _ j) :
    io.InBounds (linearBounds io) vals := by
  refine ⟨fun r other => if_neg other, ?_, ?_, ?_⟩
  · intro i j _
    rw [input]
    exact linearPortBound io declared io.inputs[i]
      (List.mem_append_left _ (List.getElem_mem i.isLt)) j
  · intro o j _
    rw [output]
    exact linearPortBound io declared io.outputs[o]
      (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem o.isLt))) j
  · intro k j _
    rw [scratch]
    exact linearPortBound io declared io.scratch[k]
      (List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem k.isLt))) j

#axiomsClean portCapacity_ge
#axiomsClean linear_io_bound
#axiomsClean ofFn_regionsFromList

end VeriTile.Triton.FP.Structural.ProgramIO
