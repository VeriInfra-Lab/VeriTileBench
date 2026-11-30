import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.Run
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.IO
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.FusedRoute.Exact (Value32)
open VeriTile.Triton.FP.StableTopKScratch (Outside Window)
open VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

abbrev interface := IO.FP.io Value32

theorem capacities {b : RegionName→Nat} {vals : interface.Inputs}
    (valid : interface.InBounds b vals) : ∀ q ∈ needs, q.2≤b q.1 := by
  intro q present
  simp only [needs,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "input0" :=
      valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1) ?_
    intro j
    have lane : TileShape.linearIndex [1] (j,PUnit.unit) < b "literal_nan" :=
      valid.2.2.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsigmoid" :=
      valid.2.2.2 (1 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=256) ?_
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit) < b "vsum_1" :=
      valid.2.2.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=256) ?_
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit) < b "vadd" :=
      valid.2.2.2 (3 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vdiv" :=
      valid.2.2.2 (4 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "visnan" :=
      valid.2.2.2 (5 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vwhere" :=
      valid.2.2.2 (6 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsort_value" :=
      valid.2.2.2 (7 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsort_index" :=
      valid.2.2.2 (8 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vto_copy" :=
      valid.2.2.2 (9 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vscatter" :=
      valid.2.2.2 (10 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vto_copy_1" :=
      valid.2.2.2 (11 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vto_copy_2" :=
      valid.2.2.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsigmoid" :=
      valid.2.2.2 (13 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=256) ?_
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit) < b "candidate_vsum_1" :=
      valid.2.2.2 (14 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=256) ?_
    intro j
    have lane : TileShape.linearIndex [256] (j,PUnit.unit) < b "candidate_vadd" :=
      valid.2.2.2 (15 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vdiv" :=
      valid.2.2.2 (16 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsort_value" :=
      valid.2.2.2 (17 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsort_index" :=
      valid.2.2.2 (18 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vscatter" :=
      valid.2.2.2 (19 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=32768) ?_
    intro j
    have lane : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vto_copy" :=
      valid.2.2.2 (20 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {i : Nat}
    (outside : interface.Outside vals r i) : Outside originalWrites r i := by
  intro q present
  simp only [originalWrites,prepareOriginalWrites,rankOriginalWrites,finishOriginalWrites,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q
  · refine outside_of_lanes (n:=1) r "literal_nan" i ?_
    intro j
    have lane : r ≠ "literal_nan" ∨ i ≠ TileShape.linearIndex [1] (j,PUnit.unit) :=
      outside.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vsigmoid" i ?_
    intro j
    have lane : r ≠ "vsigmoid" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (1 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=256) r "vsum_1" i ?_
    intro j
    have lane : r ≠ "vsum_1" ∨ i ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=256) r "vadd" i ?_
    intro j
    have lane : r ≠ "vadd" ∨ i ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (3 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vdiv" i ?_
    intro j
    have lane : r ≠ "vdiv" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (4 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "visnan" i ?_
    intro j
    have lane : r ≠ "visnan" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (5 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vwhere" i ?_
    intro j
    have lane : r ≠ "vwhere" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (6 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vsort_value" i ?_
    intro j
    have lane : r ≠ "vsort_value" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (7 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vsort_index" i ?_
    intro j
    have lane : r ≠ "vsort_index" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (8 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vto_copy" i ?_
    intro j
    have lane : r ≠ "vto_copy" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (9 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vscatter" i ?_
    intro j
    have lane : r ≠ "vscatter" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (10 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vto_copy_1" i ?_
    intro j
    have lane : r ≠ "vto_copy_1" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (11 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "vto_copy_2" i ?_
    intro j
    have lane : r ≠ "vto_copy_2" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "out" i ?_
    intro j
    have lane : r ≠ "out" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {i : Nat}
    (outside : interface.Outside vals r i) : Outside candidateWrites r i := by
  intro q present
  simp only [candidateWrites,prepareCandidateWrites,rankCandidateWrites,finishCandidateWrites,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at present
  rcases present with h | h | h | h | h | h | h | h | h <;> subst q
  · refine outside_of_lanes (n:=32768) r "candidate_vsigmoid" i ?_
    intro j
    have lane : r ≠ "candidate_vsigmoid" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (13 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=256) r "candidate_vsum_1" i ?_
    intro j
    have lane : r ≠ "candidate_vsum_1" ∨ i ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (14 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=256) r "candidate_vadd" i ?_
    intro j
    have lane : r ≠ "candidate_vadd" ∨ i ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (15 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "candidate_vdiv" i ?_
    intro j
    have lane : r ≠ "candidate_vdiv" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (16 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "candidate_vsort_value" i ?_
    intro j
    have lane : r ≠ "candidate_vsort_value" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (17 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "candidate_vsort_index" i ?_
    intro j
    have lane : r ≠ "candidate_vsort_index" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (18 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "candidate_vscatter" i ?_
    intro j
    have lane : r ≠ "candidate_vscatter" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (19 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "candidate_vto_copy" i ?_
    intro j
    have lane : r ≠ "candidate_vto_copy" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (20 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=32768) r "out" i ?_
    intro j
    have lane : r ≠ "out" ∨ i ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
