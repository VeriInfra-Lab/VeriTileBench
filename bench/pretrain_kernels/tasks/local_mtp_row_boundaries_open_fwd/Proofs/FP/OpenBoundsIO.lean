import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_open_fwd.IO
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_open_fwd.Proofs.FP.OpenWhole

namespace VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_open_fwd.SourceProof
open VeriTile Triton FP.Structural FP.MTPBoundary
open VeriTile.Triton.FP.StableTopKScratch (Window Outside Frames)
open scoped VeriTile.Spec
open scoped BigOperators
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := IO.FP.io α

private theorem complete_bound {n b : Nat} (positive : 0<n) (lanes : ∀ i : Fin n, i.val<b) : n≤b := by
  have p : n-1 < b := lanes ⟨n-1,by omega⟩
  omega

private theorem outside_interval {n : Nat} (r write : RegionName) (offset : Nat)
    (skip : ∀ k : Fin n, offset=k.val → Or (r ≠ write) (offset ≠ k.val)) :
    Or (r ≠ write) (n ≤ offset) := by
  by_cases h : offset<n
  · have out := skip ⟨offset,h⟩ rfl
    exact Or.inl (out.resolve_right (fun e=>e rfl))
  · exact Or.inr (by omega)

theorem bounds_match {α : Type} (v : (interface α).Inputs) (b : RegionName→Nat)
    (valid : (interface α).InBounds b v) : OriginalBounds b ∧ CandidateBounds b ∧ FinalBounds 5 Bool.true b := by
  have h_input0 : 128≤b "input0" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [128] (j,PUnit.unit)<b "input0" :=
      valid.2.1 (0 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_constant32f19ce4c2 : 2≤b "constant32f19ce4c2" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [2] (j,PUnit.unit)<b "constant32f19ce4c2" :=
      valid.2.1 (1 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_out : 5≤b "out" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_veq : 127≤b "veq" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "veq" :=
      valid.2.2.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vwhere : 127≤b "vwhere" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "vwhere" :=
      valid.2.2.2 (1 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vsort_value : 127≤b "vsort_value" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "vsort_value" :=
      valid.2.2.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vsort_index : 127≤b "vsort_index" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "vsort_index" :=
      valid.2.2.2 (3 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vcat : 5≤b "vcat" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "vcat" :=
      valid.2.2.2 (4 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vto_copy : 5≤b "vto_copy" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "vto_copy" :=
      valid.2.2.2 (5 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_vto_copy_1 : 5≤b "vto_copy_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "vto_copy_1" :=
      valid.2.2.2 (6 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_veq : 127≤b "candidate_veq" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_veq" :=
      valid.2.2.2 (7 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vto_copy : 127≤b "candidate_vto_copy" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vto_copy" :=
      valid.2.2.2 (8 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vcumsum : 127≤b "candidate_vcumsum" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vcumsum" :=
      valid.2.2.2 (9 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_veq_1 : 127≤b "candidate_veq_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_veq_1" :=
      valid.2.2.2 (10 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vbitwise_and : 127≤b "candidate_vbitwise_and" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vbitwise_and" :=
      valid.2.2.2 (11 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vwhere : 127≤b "candidate_vwhere" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vwhere" :=
      valid.2.2.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vsum_1 : 1≤b "candidate_vsum_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "candidate_vsum_1" :=
      valid.2.2.2 (13 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_veq_2 : 127≤b "candidate_veq_2" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_veq_2" :=
      valid.2.2.2 (14 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vbitwise_and_1 : 127≤b "candidate_vbitwise_and_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vbitwise_and_1" :=
      valid.2.2.2 (15 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vwhere_1 : 127≤b "candidate_vwhere_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [127] (j,PUnit.unit)<b "candidate_vwhere_1" :=
      valid.2.2.2 (16 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vsum_2 : 1≤b "candidate_vsum_2" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "candidate_vsum_2" :=
      valid.2.2.2 (17 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vstack : 2≤b "candidate_vstack" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [2] (j,PUnit.unit)<b "candidate_vstack" :=
      valid.2.2.2 (18 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vcat : 5≤b "candidate_vcat" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "candidate_vcat" :=
      valid.2.2.2 (19 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have h_candidate_vto_copy_1 : 5≤b "candidate_vto_copy_1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [5] (j,PUnit.unit)<b "candidate_vto_copy_1" :=
      valid.2.2.2 (20 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  exact ⟨⟨((by decide : 127≤128).trans h_input0),h_veq,h_vwhere,h_vsort_value,h_vsort_index⟩,⟨((by decide : 127≤128).trans h_input0),h_candidate_veq,h_candidate_vto_copy,h_candidate_vcumsum,h_candidate_veq_1,h_candidate_vbitwise_and,h_candidate_vwhere,h_candidate_vsum_1,h_candidate_veq_2,h_candidate_vbitwise_and_1,h_candidate_vwhere_1,h_candidate_vsum_2,h_candidate_vstack⟩,⟨h_vsort_value,h_candidate_vstack,(fun _=>h_constant32f19ce4c2),h_vcat,h_vto_copy,h_vto_copy_1,h_candidate_vcat,h_candidate_vto_copy_1,h_out⟩⟩

#axiomsClean bounds_match

end
end VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_open_fwd.SourceProof
