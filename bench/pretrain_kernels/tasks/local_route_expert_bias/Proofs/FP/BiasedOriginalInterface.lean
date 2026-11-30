import bench.pretrain_kernels.tasks.local_route_expert_bias.IO
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedComplete

namespace VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
open VeriTile Triton FP.Structural FP.RouterScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace Window Outside Frames)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := IO.FP.io α

theorem complete_bound {n b : Nat} (positive : 0<n) (lanes : ∀ i : Fin n, i.val<b) : n≤b := by
  have p : n-1 < b := lanes ⟨n-1,by omega⟩
  omega

theorem outside_interval {n : Nat} (r write : RegionName) (offset : Nat)
    (skip : ∀ k : Fin n, offset=k.val → Or (r ≠ write) (offset ≠ k.val)) :
    Or (r ≠ write) (n ≤ offset) := by
  by_cases h : offset<n
  · have out := skip ⟨offset,h⟩ rfl
    exact Or.inl (out.resolve_right (fun e=>e rfl))
  · exact Or.inr (by omega)

theorem original_bounds {α : Type} (v : (interface α).Inputs) (b : RegionName→Nat)
    (valid : (interface α).InBounds b v) : Bounds Bool.true (biasedScratch Bool.false) b := by
  intro slot present
  cases slot
  · change 32768 ≤ b "input0"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "input0" :=
      valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1 ≤ b "literal_nan"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "literal_nan" :=
      valid.2.2.2 (0 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vsigmoid"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vsigmoid" :=
      valid.2.2.2 (1 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vadd"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vadd" :=
      valid.2.2.2 (2 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "visnan"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "visnan" :=
      valid.2.2.2 (3 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vwhere"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vwhere" :=
      valid.2.2.2 (4 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vsort_value"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vsort_value" :=
      valid.2.2.2 (5 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vsort_index"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vsort_index" :=
      valid.2.2.2 (6 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "vgather_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "vgather_1" :=
      valid.2.2.2 (7 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 256 ≤ b "vsum_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit)<b "vsum_1" :=
      valid.2.2.2 (8 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 256 ≤ b "vadd_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit)<b "vadd_1" :=
      valid.2.2.2 (9 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "vdiv"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "vdiv" :=
      valid.2.2.2 (10 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 1536 ≤ b "vmul_1"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [1536] (j,PUnit.unit)<b "vmul_1" :=
      valid.2.2.2 (11 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "vscatter"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "vscatter" :=
      valid.2.2.2 (12 : Fin 26) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · change 32768 ≤ b "out"
    apply complete_bound (by decide)
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit)<b "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem original_outside {α : Type} (v : (interface α).Inputs) (r : RegionName) (offset : Nat)
    (outside : (interface α).Outside v r offset) :
    Outside (biasedCompleteWritten.map (Slot.window (biasedScratch Bool.false))) r offset := by
  intro w listed
  change w ∈ ([("literal_nan",1), ("vsigmoid",32768), ("vadd",32768), ("visnan",32768), ("vwhere",32768), ("vsort_value",32768), ("vsort_index",32768), ("vgather_1",1536), ("vsum_1",256), ("vadd_1",256), ("vdiv",1536), ("vmul_1",1536), ("vscatter",32768), ("out",32768)] : List Window) at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst w
    exact outside_interval r "literal_nan" offset (fun i _=>by
      have lane : Or (r ≠ "literal_nan") (offset ≠ TileShape.linearIndex [1] (i,PUnit.unit)) :=
        outside.2 (0 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsigmoid" offset (fun i _=>by
      have lane : Or (r ≠ "vsigmoid") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (1 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vadd" offset (fun i _=>by
      have lane : Or (r ≠ "vadd") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (2 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "visnan" offset (fun i _=>by
      have lane : Or (r ≠ "visnan") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (3 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vwhere" offset (fun i _=>by
      have lane : Or (r ≠ "vwhere") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (4 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsort_value" offset (fun i _=>by
      have lane : Or (r ≠ "vsort_value") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (5 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsort_index" offset (fun i _=>by
      have lane : Or (r ≠ "vsort_index") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (6 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vgather_1" offset (fun i _=>by
      have lane : Or (r ≠ "vgather_1") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (7 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsum_1" offset (fun i _=>by
      have lane : Or (r ≠ "vsum_1") (offset ≠ TileShape.linearIndex [256] (i,PUnit.unit)) :=
        outside.2 (8 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vadd_1" offset (fun i _=>by
      have lane : Or (r ≠ "vadd_1") (offset ≠ TileShape.linearIndex [256] (i,PUnit.unit)) :=
        outside.2 (9 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vdiv" offset (fun i _=>by
      have lane : Or (r ≠ "vdiv") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (10 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vmul_1" offset (fun i _=>by
      have lane : Or (r ≠ "vmul_1") (offset ≠ TileShape.linearIndex [1536] (i,PUnit.unit)) :=
        outside.2 (11 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vscatter" offset (fun i _=>by
      have lane : Or (r ≠ "vscatter") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.2 (12 : Fin 26) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "out" offset (fun i _=>by
      have lane : Or (r ≠ "out") (offset ≠ TileShape.linearIndex [32768] (i,PUnit.unit)) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)

#axiomsClean original_bounds
#axiomsClean original_outside

end
end VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
