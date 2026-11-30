import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.LinearMemoryBounds

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private def scratchSizes : List Nat :=
  List.replicate 288 512 ++
  [16384] ++
  List.replicate 384 512 ++
  [16384]

private def sizesFromList (sizes : List Nat) : Fin sizes.length → Nat :=
  match sizes with
  | [] => Fin.elim0
  | first :: rest => Fin.cases first (sizesFromList rest)

private theorem ofFn_sizes (sizes : List Nat) : List.ofFn (sizesFromList sizes) = sizes := by
  induction sizes with
  | nil => exact List.ofFn_zero
  | cons first rest ih =>
    change List.ofFn (fun i : Fin (rest.length + 1) =>
      Fin.cases first (sizesFromList rest) i) = first :: rest
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, ih]

private theorem map_channel_product {n : Nat} (ty : Fin n → TileDType)
    (size : Fin n → Nat) (name : Fin n → RegionName) :
    ((List.ofFn fun k => (⟨ty k, [size k], name k⟩ : IOChannel)).map
      (fun c => c.shape.product)) = List.ofFn size := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  change size k * 1 = size k
  exact Nat.mul_one _

private theorem map_channel_name {n : Nat} (ty : Fin n → TileDType)
    (size : Fin n → Nat) (name : Fin n → RegionName) :
    ((List.ofFn fun k => (⟨ty k, [size k], name k⟩ : IOChannel)).map IOChannel.buf) =
      List.ofFn name := List.map_ofFn

private theorem scratch_sizes : (interface.scratch.map (fun c => c.shape.product)) = scratchSizes := by
  calc
    _ = List.ofFn IO.core.sarity :=
      map_channel_product IO.FP.scratchStorage IO.core.sarity IO.core.sbuf
    _ = scratchSizes := by
      have arity : IO.core.sarity = sizesFromList scratchSizes := rfl
      exact (congrArg (fun f : Fin IO.core.nScr → Nat => List.ofFn f) arity).trans
        (ofFn_sizes scratchSizes)

private theorem declared_ports : (ProgramIO.linearPorts interface).map IOChannel.buf = interface.buffers := by
  have scratch_names : interface.scratch.map IOChannel.buf =
      IO.core.bufs.drop 3 := calc
    _ = List.ofFn IO.core.sbuf :=
      map_channel_name IO.FP.scratchStorage IO.core.sarity IO.core.sbuf
    _ = IO.core.bufs.drop 3 := by
      have names : IO.core.sbuf = ProgramIO.regionsFromList (IO.core.bufs.drop 3) := rfl
      exact (congrArg (fun f : Fin IO.core.nScr → RegionName => List.ofFn f) names).trans
        (ProgramIO.ofFn_regionsFromList (IO.core.bufs.drop 3))
  change (interface.inputs ++ (interface.outputs ++ interface.scratch)).map IOChannel.buf = _
  rw [List.map_append, List.map_append, scratch_names]
  rfl

private theorem port_sizes :
    ((ProgramIO.linearPorts interface).map (fun c => c.shape.product)).all
      (fun n => decide (n ≤ 16384)) = Bool.true := by
  simp only [ProgramIO.linearPorts, List.map_append, scratch_sizes]
  change ([16384, 16384] ++ ([16384] ++ scratchSizes)).all
    (fun n => decide (n ≤ 16384)) = Bool.true
  decide +kernel

private theorem declared_capacity {c : IOChannel} (port : c ∈ ProgramIO.linearPorts interface) :
    c.shape.product ≤ bounds c.buf := by
  have inBuffers : c.buf ∈ interface.buffers := by
    rw [←declared_ports]
    exact List.mem_map_of_mem port
  rw [bounds, if_pos inBuffers]
  exact of_decide_eq_true (List.all_eq_true.mp port_sizes _ (List.mem_map_of_mem port))

theorem channels_bounded :
    (∀ i : Fin interface.inputs.length,
      TileShape.product interface.inputs[i].shape ≤ bounds interface.inputs[i].buf) ∧
    (∀ o : Fin interface.outputs.length,
      TileShape.product interface.outputs[o].shape ≤ bounds interface.outputs[o].buf) := by
  constructor
  · intro i
    exact declared_capacity (List.mem_append_left _ (List.getElem_mem i.isLt))
  · intro o
    exact declared_capacity
      (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem o.isLt)))

theorem scratch_bounded (k : Fin interface.scratch.length) :
    TileShape.product interface.scratch[k].shape ≤ bounds interface.scratch[k].buf :=
  declared_capacity (List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem k.isLt)))

#axiomsClean channels_bounded
#axiomsClean scratch_bounded
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
