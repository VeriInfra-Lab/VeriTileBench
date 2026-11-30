import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.IO

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 29000000

abbrev interface := IO.FP.io Word

def regions : List (RegionName × Nat) := [
  (("parameter0" : RegionName), 65536),
  (("parameter1" : RegionName), 320),
  (("parameter2" : RegionName), 320),
  (("input0" : RegionName), 20480),
  (("input1" : RegionName), 1),
  (("out" : RegionName), 20480),
  (("vmul" : RegionName), 65536),
  (("vgt" : RegionName), 320),
  (("vto_copy" : RegionName), 320),
  (("vmm" : RegionName), 327680),
  (("vto_copy_1" : RegionName), 327680),
  (("vmax_1_value" : RegionName), 320),
  (("vmax_1_index" : RegionName), 320),
  (("vsub" : RegionName), 327680),
  (("vexp" : RegionName), 327680),
  (("vsum_1" : RegionName), 320),
  (("vto_copy_2" : RegionName), 1),
  (("vmul_2" : RegionName), 320),
  (("vneg_1" : RegionName), 320),
  (("vneg_2" : RegionName), 320),
  (("vsub_3" : RegionName), 327680),
  (("vexp_1" : RegionName), 327680),
  (("vdiv" : RegionName), 320),
  (("vmul_3" : RegionName), 327680),
  (("vneg_3" : RegionName), 327680),
  (("vsum_4" : RegionName), 320),
  (("vadd" : RegionName), 320),
  (("vneg_4" : RegionName), 327680),
  (("vscatter_add" : RegionName), 320),
  (("vgather_1" : RegionName), 320),
  (("vadd_1" : RegionName), 320),
  (("vadd_2" : RegionName), 327680),
  (("vscatter" : RegionName), 327680),
  (("vgather_2" : RegionName), 320),
  (("vadd_3" : RegionName), 320),
  (("vadd_4" : RegionName), 327680),
  (("vscatter_1" : RegionName), 327680),
  (("vto_copy_3" : RegionName), 327680),
  (("vmm_1" : RegionName), 20480),
  (("candidate_vmul" : RegionName), 65536),
  (("candidate_vgt" : RegionName), 320),
  (("candidate_vto_copy" : RegionName), 320),
  (("candidate_vto_copy_5" : RegionName), 1),
  (("candidate_vmm_4" : RegionName), 98304),
  (("candidate_vto_copy_6" : RegionName), 98304),
  (("candidate_vmax_5_value" : RegionName), 96),
  (("candidate_vmax_5_index" : RegionName), 96),
  (("candidate_vsub_12" : RegionName), 98304),
  (("candidate_vexp_4" : RegionName), 98304),
  (("candidate_vsum_10" : RegionName), 96),
  (("candidate_vlog_4" : RegionName), 96),
  (("candidate_vgather_4" : RegionName), 96),
  (("candidate_vsub_13" : RegionName), 96),
  (("candidate_vsub_14" : RegionName), 96),
  (("candidate_vneg_4" : RegionName), 96),
  (("candidate_vmul_5" : RegionName), 96),
  (("candidate_vsum_11" : RegionName), 1),
  (("candidate_vmul_6" : RegionName), 1),
  (("candidate_vmul_7" : RegionName), 1),
  (("candidate_vmul_8" : RegionName), 96),
  (("candidate_vneg_5" : RegionName), 96),
  (("candidate_vneg_6" : RegionName), 96),
  (("candidate_vsub_15" : RegionName), 98304),
  (("candidate_vexp_5" : RegionName), 98304),
  (("candidate_vdiv" : RegionName), 96),
  (("candidate_vmul_9" : RegionName), 98304),
  (("candidate_vneg_7" : RegionName), 98304),
  (("candidate_vsum_12" : RegionName), 96),
  (("candidate_vadd_4" : RegionName), 96),
  (("candidate_vneg_8" : RegionName), 98304),
  (("candidate_vscatter_add" : RegionName), 96),
  (("candidate_vgather_5" : RegionName), 96),
  (("candidate_vadd_5" : RegionName), 96),
  (("candidate_vadd_6" : RegionName), 98304),
  (("candidate_vscatter" : RegionName), 98304),
  (("candidate_vgather_6" : RegionName), 96),
  (("candidate_vadd_7" : RegionName), 96),
  (("candidate_vadd_8" : RegionName), 98304),
  (("candidate_vscatter_1" : RegionName), 98304),
  (("candidate_vto_copy_7" : RegionName), 98304),
  (("candidate_vmm_5" : RegionName), 6144),
  (("candidate_vslice_scatter" : RegionName), 20480),
  (("candidate_vmm_7" : RegionName), 98304),
  (("candidate_vto_copy_10" : RegionName), 98304),
  (("candidate_vmax_6_value" : RegionName), 96),
  (("candidate_vmax_6_index" : RegionName), 96),
  (("candidate_vsub_16" : RegionName), 98304),
  (("candidate_vexp_6" : RegionName), 98304),
  (("candidate_vsum_13" : RegionName), 96),
  (("candidate_vlog_5" : RegionName), 96),
  (("candidate_vgather_7" : RegionName), 96),
  (("candidate_vsub_17" : RegionName), 96),
  (("candidate_vsub_18" : RegionName), 96),
  (("candidate_vneg_9" : RegionName), 96),
  (("candidate_vmul_10" : RegionName), 96),
  (("candidate_vsum_14" : RegionName), 1),
  (("candidate_vmul_11" : RegionName), 1),
  (("candidate_vmul_12" : RegionName), 1),
  (("candidate_vmul_13" : RegionName), 96),
  (("candidate_vneg_10" : RegionName), 96),
  (("candidate_vneg_11" : RegionName), 96),
  (("candidate_vsub_19" : RegionName), 98304),
  (("candidate_vexp_7" : RegionName), 98304),
  (("candidate_vdiv_1" : RegionName), 96),
  (("candidate_vmul_14" : RegionName), 98304),
  (("candidate_vneg_12" : RegionName), 98304),
  (("candidate_vsum_15" : RegionName), 96),
  (("candidate_vadd_10" : RegionName), 96),
  (("candidate_vneg_13" : RegionName), 98304),
  (("candidate_vscatter_add_1" : RegionName), 96),
  (("candidate_vgather_8" : RegionName), 96),
  (("candidate_vadd_11" : RegionName), 96),
  (("candidate_vadd_12" : RegionName), 98304),
  (("candidate_vscatter_2" : RegionName), 98304),
  (("candidate_vgather_9" : RegionName), 96),
  (("candidate_vadd_13" : RegionName), 96),
  (("candidate_vadd_14" : RegionName), 98304),
  (("candidate_vscatter_3" : RegionName), 98304),
  (("candidate_vto_copy_11" : RegionName), 98304),
  (("candidate_vmm_8" : RegionName), 6144),
  (("candidate_vslice_scatter_1" : RegionName), 20480),
  (("candidate_vmm_10" : RegionName), 98304),
  (("candidate_vto_copy_14" : RegionName), 98304),
  (("candidate_vmax_7_value" : RegionName), 96),
  (("candidate_vmax_7_index" : RegionName), 96),
  (("candidate_vsub_20" : RegionName), 98304),
  (("candidate_vexp_8" : RegionName), 98304),
  (("candidate_vsum_16" : RegionName), 96),
  (("candidate_vlog_6" : RegionName), 96),
  (("candidate_vgather_10" : RegionName), 96),
  (("candidate_vsub_21" : RegionName), 96),
  (("candidate_vsub_22" : RegionName), 96),
  (("candidate_vneg_14" : RegionName), 96),
  (("candidate_vmul_15" : RegionName), 96),
  (("candidate_vsum_17" : RegionName), 1),
  (("candidate_vmul_16" : RegionName), 1),
  (("candidate_vmul_17" : RegionName), 1),
  (("candidate_vmul_18" : RegionName), 96),
  (("candidate_vneg_15" : RegionName), 96),
  (("candidate_vneg_16" : RegionName), 96),
  (("candidate_vsub_23" : RegionName), 98304),
  (("candidate_vexp_9" : RegionName), 98304),
  (("candidate_vdiv_2" : RegionName), 96),
  (("candidate_vmul_19" : RegionName), 98304),
  (("candidate_vneg_17" : RegionName), 98304),
  (("candidate_vsum_18" : RegionName), 96),
  (("candidate_vadd_16" : RegionName), 96),
  (("candidate_vneg_18" : RegionName), 98304),
  (("candidate_vscatter_add_2" : RegionName), 96),
  (("candidate_vgather_11" : RegionName), 96),
  (("candidate_vadd_17" : RegionName), 96),
  (("candidate_vadd_18" : RegionName), 98304),
  (("candidate_vscatter_4" : RegionName), 98304),
  (("candidate_vgather_12" : RegionName), 96),
  (("candidate_vadd_19" : RegionName), 96),
  (("candidate_vadd_20" : RegionName), 98304),
  (("candidate_vscatter_5" : RegionName), 98304),
  (("candidate_vto_copy_15" : RegionName), 98304),
  (("candidate_vmm_11" : RegionName), 6144),
  (("candidate_vslice_scatter_2" : RegionName), 20480),
  (("candidate_vmm_13" : RegionName), 32768),
  (("candidate_vto_copy_18" : RegionName), 32768),
  (("candidate_vmax_8_value" : RegionName), 32),
  (("candidate_vmax_8_index" : RegionName), 32),
  (("candidate_vsub_24" : RegionName), 32768),
  (("candidate_vexp_10" : RegionName), 32768),
  (("candidate_vsum_19" : RegionName), 32),
  (("candidate_vlog_7" : RegionName), 32),
  (("candidate_vgather_13" : RegionName), 32),
  (("candidate_vsub_25" : RegionName), 32),
  (("candidate_vsub_26" : RegionName), 32),
  (("candidate_vneg_19" : RegionName), 32),
  (("candidate_vmul_20" : RegionName), 32),
  (("candidate_vsum_20" : RegionName), 1),
  (("candidate_vmul_21" : RegionName), 1),
  (("candidate_vmul_22" : RegionName), 1),
  (("candidate_vmul_23" : RegionName), 32),
  (("candidate_vneg_20" : RegionName), 32),
  (("candidate_vneg_21" : RegionName), 32),
  (("candidate_vsub_27" : RegionName), 32768),
  (("candidate_vexp_11" : RegionName), 32768),
  (("candidate_vdiv_3" : RegionName), 32),
  (("candidate_vmul_24" : RegionName), 32768),
  (("candidate_vneg_22" : RegionName), 32768),
  (("candidate_vsum_21" : RegionName), 32),
  (("candidate_vadd_22" : RegionName), 32),
  (("candidate_vneg_23" : RegionName), 32768),
  (("candidate_vscatter_add_3" : RegionName), 32),
  (("candidate_vgather_14" : RegionName), 32),
  (("candidate_vadd_23" : RegionName), 32),
  (("candidate_vadd_24" : RegionName), 32768),
  (("candidate_vscatter_6" : RegionName), 32768),
  (("candidate_vgather_15" : RegionName), 32),
  (("candidate_vadd_25" : RegionName), 32),
  (("candidate_vadd_26" : RegionName), 32768),
  (("candidate_vscatter_7" : RegionName), 32768),
  (("candidate_vto_copy_19" : RegionName), 32768),
  (("candidate_vmm_14" : RegionName), 2048),
  (("candidate_vslice_scatter_3" : RegionName), 20480)]

def Fits (b : RegionName → Nat) : Prop :=
  ∀ r n, (r,n) ∈ regions → n ≤ b r

def outputPorts := interface.outputs ++ interface.scratch

def activeRegion (p : IOChannel) : RegionName × Nat :=
  (p.buf, p.shape.headD 0)

theorem known_regions : (interface.inputs ++ outputPorts).map activeRegion = regions := by
  decide +kernel

theorem flat_inputs :
    interface.inputs.all (fun p => decide (p.shape = [p.shape.headD 0])) = Bool.true := by
  decide +kernel
theorem flat_outputs :
    interface.outputs.all (fun p => decide (p.shape = [p.shape.headD 0])) = Bool.true := by
  decide +kernel
theorem flat_scratch :
    interface.scratch.all (fun p => decide (p.shape = [p.shape.headD 0])) = Bool.true := by
  decide +kernel

theorem flat_index {n : Nat} (i : Fin n) :
    TileShape.linearIndex [n] (i,PUnit.unit)=i.val := by
  simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem region_capacity (ports : List IOChannel) (limits : RegionName → Nat)
    (flat : ports.all (fun p => decide (p.shape=[p.shape.headD 0])) = Bool.true)
    (safe : ∀ (i : Fin ports.length) (j : TileIndex ports[i].shape),
      TileShape.linearIndex ports[i].shape j < limits ports[i].buf)
    (p : RegionName × Nat) (found : p∈ports.map activeRegion) :
    p.2 ≤ limits p.1 := by
  rcases List.mem_map.mp found with ⟨port,inPorts,rfl⟩
  obtain ⟨i,fit,hit⟩ := List.getElem_of_mem inPorts
  let ix : Fin ports.length := ⟨i,fit⟩
  have applies : ∀ j : TileIndex port.shape, TileShape.linearIndex port.shape j<limits port.buf := by
    change ports[ix] = port at hit
    rw [←hit]
    exact safe ix
  have shape := of_decide_eq_true (List.all_eq_true.mp flat port inPorts)
  let n := port.shape.headD 0
  change port.shape = [n] at shape
  rw [shape] at applies
  change n ≤ limits port.buf
  by_cases empty : n=0
  · omega
  · have last : n-1<n := by omega
    have seen := applies ((⟨n-1,last⟩ : Fin n),PUnit.unit)
    rw [flat_index] at seen
    exact Nat.le_of_pred_lt (by omega)

theorem capacities {b : RegionName → Nat} {vals : interface.Inputs}
    (safe : interface.InBounds b vals) : Fits b := by
  intro r n used
  have mem : (r,n) ∈ interface.inputs.map activeRegion ++
      interface.outputs.map activeRegion ++ interface.scratch.map activeRegion := by
    rw [←known_regions] at used
    simpa only [List.map_append,outputPorts,List.append_assoc] using used
  rcases List.mem_append.mp mem with yes | yes
  · rcases List.mem_append.mp yes with given | returned
    · exact region_capacity _ b flat_inputs (fun i j => safe.2.1 i j trivial) _ given
    · exact region_capacity _ b flat_outputs (fun i j => safe.2.2.1 i j trivial) _ returned
  · exact region_capacity _ b flat_scratch (fun i j => safe.2.2.2 i j trivial) _ yes

def FrameOutside (writes : List (RegionName × Nat)) (r : RegionName) (i : Nat) : Prop :=
  ∀ p ∈ writes, r ≠ p.1 ∨ p.2 ≤ i

theorem region_outside (ports : List IOChannel) (r : RegionName) (offset : Nat)
    (flat : ports.all (fun p => decide (p.shape=[p.shape.headD 0])) = Bool.true)
    (ext : ∀ (i : Fin ports.length) (j : TileIndex ports[i].shape),
      r ≠ ports[i].buf ∨ offset ≠ TileShape.linearIndex ports[i].shape j) :
    FrameOutside (ports.map activeRegion) r offset := by
  intro p found
  rcases List.mem_map.mp found with ⟨port,inPorts,rfl⟩
  obtain ⟨i,fit,hit⟩ := List.getElem_of_mem inPorts
  let ix : Fin ports.length := ⟨i,fit⟩
  have applies : ∀ j : TileIndex port.shape, r ≠ port.buf ∨ offset ≠ TileShape.linearIndex port.shape j := by
    change ports[ix] = port at hit
    rw [←hit]
    exact ext ix
  have shape := of_decide_eq_true (List.all_eq_true.mp flat port inPorts)
  let n := port.shape.headD 0
  change port.shape = [n] at shape
  rw [shape] at applies
  change r ≠ port.buf ∨ n ≤ offset
  by_cases inside : offset<n
  · have covered := applies ((⟨offset,inside⟩ : Fin n),PUnit.unit)
    rw [flat_index] at covered
    exact Or.inl (covered.resolve_right (fun h => h rfl))
  · exact Or.inr (by omega)

theorem outside_io {vals : interface.Inputs} {r : RegionName} {offset : Nat}
    (ext : interface.Outside vals r offset) :
    FrameOutside (outputPorts.map activeRegion) r offset := by
  intro p found
  rw [outputPorts,List.map_append] at found
  rcases List.mem_append.mp found with returned | scratch
  · exact region_outside _ r offset flat_outputs (fun i j => ext.1 i j trivial) _ returned
  · exact region_outside _ r offset flat_scratch (fun i j => ext.2 i j trivial) _ scratch

theorem labels_in_range {vals : interface.Inputs} {s : State Word}
    (typed : interface.InputCells vals s) (admitted : IO.FP.admissible vals) :
    ∀ i, i < 320 → 0 ≤ (s.mem "parameter1" i).read .int := by
  intro i bound
  let row : Fin 320 := ⟨i,bound⟩
  have h := typed (1 : Fin 5) (row,PUnit.unit) trivial
  change s.mem "parameter1" (TileShape.linearIndex [320] (row,PUnit.unit)) =
    Cell.mk .int (vals (1 : Fin 5) (row,PUnit.unit)) at h
  rw [flat_index] at h
  change s.mem "parameter1" i = _ at h
  rw [h,Cell.read_same]
  exact (admitted row).1

#axiomsClean known_regions
#axiomsClean capacities
#axiomsClean outside_io
#axiomsClean labels_in_range
end
end VeriTile.Triton.FP.ChunkedLM.DX
