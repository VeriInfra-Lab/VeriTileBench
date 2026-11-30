import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.Run
import bench.pretrain_kernels.tasks.local_fused_router.IO
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.RouterScratch
open VeriTile.Bench.PretrainKernels.local_fused_router
open StableTopKScratch (Outside)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
abbrev interface := IO.FP.io Value32

theorem originalBounds {b : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds b vals) : Bounds Bool.false originalScratch b := by
  intro slot allowed
  cases slot
  · change 32768≤b "input0"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "input0" := valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1≤b "literal_nan"
    refine bound_of_lanes (n:=1) ?_
    intro j
    have h : TileShape.linearIndex [1] (j,PUnit.unit) < b "literal_nan" := valid.2.2.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "vsigmoid"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsigmoid" := valid.2.2.2 (1 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · exact (allowed.elim (fun h => h rfl) (fun h => Bool.noConfusion h)).elim
  · change 32768≤b "visnan"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "visnan" := valid.2.2.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "vwhere"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vwhere" := valid.2.2.2 (3 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "vsort_value"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsort_value" := valid.2.2.2 (4 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "vsort_index"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vsort_index" := valid.2.2.2 (5 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "vgather"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "vgather" := valid.2.2.2 (6 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 256≤b "vsum_1"
    refine bound_of_lanes (n:=256) ?_
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < b "vsum_1" := valid.2.2.2 (7 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 256≤b "vadd"
    refine bound_of_lanes (n:=256) ?_
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < b "vadd" := valid.2.2.2 (8 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "vdiv"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "vdiv" := valid.2.2.2 (9 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "vmul"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "vmul" := valid.2.2.2 (10 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "vscatter"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "vscatter" := valid.2.2.2 (11 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "out"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "out" := valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) : Outside originalWrites r off := by
  intro region present
  simp only [originalWrites,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst region
  · refine outside_of_lanes (n:=1) r "literal_nan" off ?_
    intro j
    have excluded : r ≠ "literal_nan" ∨ off ≠ TileShape.linearIndex [1] (j,PUnit.unit) :=
      outside.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "vsigmoid" off ?_
    intro j
    have excluded : r ≠ "vsigmoid" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (1 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "visnan" off ?_
    intro j
    have excluded : r ≠ "visnan" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "vwhere" off ?_
    intro j
    have excluded : r ≠ "vwhere" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (3 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "vsort_value" off ?_
    intro j
    have excluded : r ≠ "vsort_value" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (4 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "vsort_index" off ?_
    intro j
    have excluded : r ≠ "vsort_index" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (5 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "vgather" off ?_
    intro j
    have excluded : r ≠ "vgather" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (6 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=256) r "vsum_1" off ?_
    intro j
    have excluded : r ≠ "vsum_1" ∨ off ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (7 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=256) r "vadd" off ?_
    intro j
    have excluded : r ≠ "vadd" ∨ off ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (8 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "vdiv" off ?_
    intro j
    have excluded : r ≠ "vdiv" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (9 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "vmul" off ?_
    intro j
    have excluded : r ≠ "vmul" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (10 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "vscatter" off ?_
    intro j
    have excluded : r ≠ "vscatter" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (11 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "out" off ?_
    intro j
    have excluded : r ≠ "out" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded

theorem candidateBounds {b : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds b vals) : Bounds Bool.false fusedScratch b := by
  intro slot allowed
  cases slot
  · change 32768≤b "input0"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "input0" := valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1≤b "literal_nan"
    refine bound_of_lanes (n:=1) ?_
    intro j
    have h : TileShape.linearIndex [1] (j,PUnit.unit) < b "literal_nan" := valid.2.2.2 (0 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "candidate_vsigmoid"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsigmoid" := valid.2.2.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · exact (allowed.elim (fun h => h rfl) (fun h => Bool.noConfusion h)).elim
  · change 32768≤b "visnan"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "visnan" := valid.2.2.2 (2 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "candidate_vsigmoid"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsigmoid" := valid.2.2.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "candidate_vsort_value"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsort_value" := valid.2.2.2 (13 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "candidate_vsort_index"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vsort_index" := valid.2.2.2 (14 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "candidate_vgather"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "candidate_vgather" := valid.2.2.2 (15 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 256≤b "candidate_vsum_1"
    refine bound_of_lanes (n:=256) ?_
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < b "candidate_vsum_1" := valid.2.2.2 (16 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 256≤b "candidate_vadd"
    refine bound_of_lanes (n:=256) ?_
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < b "candidate_vadd" := valid.2.2.2 (17 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "candidate_vdiv"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "candidate_vdiv" := valid.2.2.2 (18 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 1536≤b "candidate_vmul"
    refine bound_of_lanes (n:=1536) ?_
    intro j
    have h : TileShape.linearIndex [1536] (j,PUnit.unit) < b "candidate_vmul" := valid.2.2.2 (19 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "candidate_vscatter"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "candidate_vscatter" := valid.2.2.2 (20 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · change 32768≤b "out"
    refine bound_of_lanes (n:=32768) ?_
    intro j
    have h : TileShape.linearIndex [32768] (j,PUnit.unit) < b "out" := valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) : Outside candidateWrites r off := by
  intro region present
  simp only [candidateWrites,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h <;> subst region
  · refine outside_of_lanes (n:=32768) r "candidate_vsigmoid" off ?_
    intro j
    have excluded : r ≠ "candidate_vsigmoid" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (12 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "candidate_vsort_value" off ?_
    intro j
    have excluded : r ≠ "candidate_vsort_value" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (13 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "candidate_vsort_index" off ?_
    intro j
    have excluded : r ≠ "candidate_vsort_index" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (14 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "candidate_vgather" off ?_
    intro j
    have excluded : r ≠ "candidate_vgather" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (15 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=256) r "candidate_vsum_1" off ?_
    intro j
    have excluded : r ≠ "candidate_vsum_1" ∨ off ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (16 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=256) r "candidate_vadd" off ?_
    intro j
    have excluded : r ≠ "candidate_vadd" ∨ off ≠ TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (17 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "candidate_vdiv" off ?_
    intro j
    have excluded : r ≠ "candidate_vdiv" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=1536) r "candidate_vmul" off ?_
    intro j
    have excluded : r ≠ "candidate_vmul" ∨ off ≠ TileShape.linearIndex [1536] (j,PUnit.unit) :=
      outside.2 (19 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "candidate_vscatter" off ?_
    intro j
    have excluded : r ≠ "candidate_vscatter" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (20 : Fin 21) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded
  · refine outside_of_lanes (n:=32768) r "out" off ?_
    intro j
    have excluded : r ≠ "out" ∨ off ≠ TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using excluded

#axiomsClean originalBounds
#axiomsClean candidateBounds
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FusedRoute.Exact
