import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedOriginalInterface

namespace VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
open VeriTile Triton FP.Structural FP.RouterScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace Window Outside Frames)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem candidate_bounds {α : Type} (v : (interface α).Inputs) (b : RegionName→Nat)
    (valid : (interface α).InBounds b v) : Bounds Bool.true (biasedScratch Bool.true) b := by
  intro slot present
  cases slot
  · change 32768 ≤ b "input0"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "input0" :=
      valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1 ≤ b "candidate_literal_nan"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "candidate_literal_nan" :=
      valid.2.2.2 (13 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vsigmoid"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vsigmoid" :=
      valid.2.2.2 (14 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vadd"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vadd" :=
      valid.2.2.2 (15 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_visnan"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_visnan" :=
      valid.2.2.2 (16 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vwhere"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vwhere" :=
      valid.2.2.2 (17 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vsort_value"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vsort_value" :=
      valid.2.2.2 (18 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vsort_index"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vsort_index" :=
      valid.2.2.2 (19 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "candidate_vgather_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "candidate_vgather_1" :=
      valid.2.2.2 (20 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 256 ≤ b "candidate_vsum_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit)<b "candidate_vsum_1" :=
      valid.2.2.2 (21 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 256 ≤ b "candidate_vadd_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit)<b "candidate_vadd_1" :=
      valid.2.2.2 (22 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "candidate_vdiv"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "candidate_vdiv" :=
      valid.2.2.2 (23 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "candidate_vmul_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "candidate_vmul_1" :=
      valid.2.2.2 (24 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "candidate_vscatter"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "candidate_vscatter" :=
      valid.2.2.2 (25 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "out"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem candidate_outside {α : Type} (v : (interface α).Inputs) (r : RegionName) (offset : Nat)
    (outside : (interface α).Outside v r offset) :
    Outside (biasedCompleteWritten.map (Slot.window (biasedScratch Bool.true))) r offset := by
  intro w listed
  change w ∈ ([("candidate_literal_nan",1), ("candidate_vsigmoid",32768), ("candidate_vadd",32768), ("candidate_visnan",32768), ("candidate_vwhere",32768), ("candidate_vsort_value",32768), ("candidate_vsort_index",32768), ("candidate_vgather_1",1536), ("candidate_vsum_1",256), ("candidate_vadd_1",256), ("candidate_vdiv",1536), ("candidate_vmul_1",1536), ("candidate_vscatter",32768), ("out",32768)] : List Window) at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst w
    exact outside_interval r "candidate_literal_nan" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_literal_nan") (offset ≠ TileShape.linearIndex [1] (i,PUnit.unit)) :=
        outside.2 (13 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsigmoid" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vsigmoid") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (14 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vadd" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vadd") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (15 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_visnan" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_visnan") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (16 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vwhere" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vwhere") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (17 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsort_value" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vsort_value") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (18 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsort_index" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vsort_index") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (19 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vgather_1" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vgather_1") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (20 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsum_1" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vsum_1") (offset ≠ TileShape.linearIndex [256] (i,PUnit.unit)) :=
        outside.2 (21 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vadd_1" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vadd_1") (offset ≠ TileShape.linearIndex [256] (i,PUnit.unit)) :=
        outside.2 (22 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vdiv" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vdiv") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (23 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vmul_1" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vmul_1") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (24 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vscatter" offset (fun i _=>by
      have lane : Or (r ≠ "candidate_vscatter") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (25 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "out" offset (fun i _=>by
      have lane : Or (r ≠ "out") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)

#axiomsClean candidate_bounds
#axiomsClean candidate_outside

end
end VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
