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

theorem candidate_outside {α : Type} (v : (interface α).Inputs) (r : RegionName) (offset : Nat)
    (outside : (interface α).Outside v r offset) :
    Outside candidateClosedWrites r offset := by
  intro w listed
  change w ∈ ([("candidate_veq",127), ("candidate_vto_copy",127), ("candidate_vcumsum",127), ("candidate_veq_1",127), ("candidate_vbitwise_and",127), ("candidate_vwhere",127), ("candidate_vsum_1",1), ("candidate_veq_2",127), ("candidate_vbitwise_and_1",127), ("candidate_vwhere_1",127), ("candidate_vsum_2",1), ("candidate_vstack",2), ("candidate_vcat",4), ("candidate_vto_copy_1",4), ("out",4)] : List Window) at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · subst w
    exact outside_interval r "candidate_veq" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_veq") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (7 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vto_copy" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vto_copy") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (8 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vcumsum" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vcumsum") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (9 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_veq_1" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_veq_1") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (10 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vbitwise_and" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vbitwise_and") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (11 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vwhere" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vwhere") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (12 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsum_1" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vsum_1") (offset ≠ TileShape.linearIndex [1] (j,PUnit.unit)) :=
        outside.2 (13 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_veq_2" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_veq_2") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (14 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vbitwise_and_1" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vbitwise_and_1") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (15 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vwhere_1" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vwhere_1") (offset ≠ TileShape.linearIndex [127] (j,PUnit.unit)) :=
        outside.2 (16 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vsum_2" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vsum_2") (offset ≠ TileShape.linearIndex [1] (j,PUnit.unit)) :=
        outside.2 (17 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vstack" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vstack") (offset ≠ TileShape.linearIndex [2] (j,PUnit.unit)) :=
        outside.2 (18 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vcat" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vcat") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.2 (19 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "candidate_vto_copy_1" offset (fun j _=>by
      have lane : Or (r ≠ "candidate_vto_copy_1") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.2 (20 : Fin 21) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)
  · subst w
    exact outside_interval r "out" offset (fun j _=>by
      have lane : Or (r ≠ "out") (offset ≠ TileShape.linearIndex [4] (j,PUnit.unit)) :=
        outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane)

#axiomsClean candidate_outside

end
end VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.SourceProof
