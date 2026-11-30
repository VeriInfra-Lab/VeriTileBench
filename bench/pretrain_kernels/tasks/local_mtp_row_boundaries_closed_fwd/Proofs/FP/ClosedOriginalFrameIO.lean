import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedBoundsIO

namespace VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.SourceProof
open VeriTile Triton FP.MTPBoundary
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Outside Frames)
open scoped VeriTile.Spec
open scoped BigOperators
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

private theorem outside_interval {n : Nat} (r write : RegionName) (offset : Nat)
    (skip : ∀ k : Fin n, offset=k.val → Or (r ≠ write) (offset ≠ k.val)) :
    Or (r ≠ write) (n ≤ offset) := by
  by_cases h : offset<n
  · have out := skip ⟨offset,h⟩ rfl
    exact Or.inl (out.resolve_right (fun e=>e rfl))
  · exact Or.inr (by omega)

theorem original_outside {α : Type} (v : (interface α).Inputs) (r : RegionName) (offset : Nat)
    (outside : (interface α).Outside v r offset) :
    Outside originalClosedWrites r offset := by
  intro w listed
  change w ∈ ([("veq",127), ("vwhere",127), ("vsort_value",127), ("vsort_index",127), ("vcat",4), ("vto_copy",4), ("vto_copy_1",4), ("out",4)] : List Window) at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst w
    exact outside_interval r "veq" offset (fun j _=>by
      have lane : Or (r ≠ "veq") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (0 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vwhere" offset (fun j _=>by
      have lane : Or (r ≠ "vwhere") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (1 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsort_value" offset (fun j _=>by
      have lane : Or (r ≠ "vsort_value") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (2 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vsort_index" offset (fun j _=>by
      have lane : Or (r ≠ "vsort_index") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (3 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vcat" offset (fun j _=>by
      have lane : Or (r ≠ "vcat") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.2 (4 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vto_copy" offset (fun j _=>by
      have lane : Or (r ≠ "vto_copy") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.2 (5 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "vto_copy_1" offset (fun j _=>by
      have lane : Or (r ≠ "vto_copy_1") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.2 (6 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "out" offset (fun j _=>by
      have lane : Or (r ≠ "out") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)

#axiomsClean original_outside

end
end VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.SourceProof
