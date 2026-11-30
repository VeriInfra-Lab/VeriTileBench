import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Run
import bench.pretrain_kernels.tasks.local_rope_dx.IO
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds Exterior)
open VeriTile.Bench.PretrainKernels.local_rope_dx
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : needs.Fits bounds := by
  intro p present
  simp only [needs,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "input0" :=
      valid.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (0 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vdiv" :=
      valid.2.2.2 (1 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vpow_1" :=
      valid.2.2.2 (2 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vreciprocal" :=
      valid.2.2.2 (3 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (4 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=128) ?_
    intro j
    have lane : TileShape.linearIndex [128] (j,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (5 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=8192) ?_
    intro j
    have lane : TileShape.linearIndex [8192] (j,PUnit.unit) < bounds "vbmm" :=
      valid.2.2.2 (6 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vcat_1" :=
      valid.2.2.2 (7 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vcos" :=
      valid.2.2.2 (8 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vmul_3" :=
      valid.2.2.2 (9 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vsin" :=
      valid.2.2.2 (10 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vmul_4" :=
      valid.2.2.2 (11 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vto_copy_3" :=
      valid.2.2.2 (12 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "vto_copy_4" :=
      valid.2.2.2 (13 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vmul_9" :=
      valid.2.2.2 (14 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=262144) ?_
    intro j
    have lane : TileShape.linearIndex [262144] (j,PUnit.unit) < bounds "vneg_2" :=
      valid.2.2.2 (15 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vslice_backward" :=
      valid.2.2.2 (16 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vslice_backward_1" :=
      valid.2.2.2 (17 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vadd_2" :=
      valid.2.2.2 (18 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vmul_10" :=
      valid.2.2.2 (19 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "vadd_3" :=
      valid.2.2.2 (20 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (21 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "candidate_vdiv" :=
      valid.2.2.2 (22 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "candidate_vpow_1" :=
      valid.2.2.2 (23 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "candidate_vreciprocal" :=
      valid.2.2.2 (24 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=64) ?_
    intro j
    have lane : TileShape.linearIndex [64] (j,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (25 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=8192) ?_
    intro j
    have lane : TileShape.linearIndex [8192] (j,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (26 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vcat" :=
      valid.2.2.2 (27 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vcos" :=
      valid.2.2.2 (28 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vmul_3" :=
      valid.2.2.2 (29 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vsin" :=
      valid.2.2.2 (30 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vmul_4" :=
      valid.2.2.2 (31 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (32 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=16384) ?_
    intro j
    have lane : TileShape.linearIndex [16384] (j,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      valid.2.2.2 (33 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vmul_7" :=
      valid.2.2.2 (34 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=262144) ?_
    intro j
    have lane : TileShape.linearIndex [262144] (j,PUnit.unit) < bounds "candidate_vneg_1" :=
      valid.2.2.2 (35 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vcat_3" :=
      valid.2.2.2 (36 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vmul_8" :=
      valid.2.2.2 (37 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vadd_1" :=
      valid.2.2.2 (38 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vslice_backward" :=
      valid.2.2.2 (39 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=524288) ?_
    intro j
    have lane : TileShape.linearIndex [524288] (j,PUnit.unit) < bounds "candidate_vadd_2" :=
      valid.2.2.2 (40 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {i : Nat}
    (outside : interface.Outside vals r i) : Exterior originalWrites r i := by
  intro p present
  simp only [originalWrites,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine outside_of_lanes (n:=64) r "vto_copy" i ?_
    intro j
    have lane : r ≠ "vto_copy" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (0 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "vdiv" i ?_
    intro j
    have lane : r ≠ "vdiv" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (1 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "vpow_1" i ?_
    intro j
    have lane : r ≠ "vpow_1" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (2 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "vreciprocal" i ?_
    intro j
    have lane : r ≠ "vreciprocal" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (3 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "vmul" i ?_
    intro j
    have lane : r ≠ "vmul" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (4 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=128) r "vto_copy_2" i ?_
    intro j
    have lane : r ≠ "vto_copy_2" ∨ i ≠ TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (5 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=8192) r "vbmm" i ?_
    intro j
    have lane : r ≠ "vbmm" ∨ i ≠ TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (6 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vcat_1" i ?_
    intro j
    have lane : r ≠ "vcat_1" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (7 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vcos" i ?_
    intro j
    have lane : r ≠ "vcos" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (8 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vmul_3" i ?_
    intro j
    have lane : r ≠ "vmul_3" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (9 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vsin" i ?_
    intro j
    have lane : r ≠ "vsin" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (10 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vmul_4" i ?_
    intro j
    have lane : r ≠ "vmul_4" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (11 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vto_copy_3" i ?_
    intro j
    have lane : r ≠ "vto_copy_3" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (12 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "vto_copy_4" i ?_
    intro j
    have lane : r ≠ "vto_copy_4" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (13 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vmul_9" i ?_
    intro j
    have lane : r ≠ "vmul_9" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (14 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=262144) r "vneg_2" i ?_
    intro j
    have lane : r ≠ "vneg_2" ∨ i ≠ TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (15 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vslice_backward" i ?_
    intro j
    have lane : r ≠ "vslice_backward" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (16 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vslice_backward_1" i ?_
    intro j
    have lane : r ≠ "vslice_backward_1" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (17 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vadd_2" i ?_
    intro j
    have lane : r ≠ "vadd_2" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (18 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vmul_10" i ?_
    intro j
    have lane : r ≠ "vmul_10" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (19 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "vadd_3" i ?_
    intro j
    have lane : r ≠ "vadd_3" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (20 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "out" i ?_
    intro j
    have lane : r ≠ "out" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {i : Nat}
    (outside : interface.Outside vals r i) : Exterior candidateWrites r i := by
  intro p present
  simp only [candidateWrites,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine outside_of_lanes (n:=64) r "candidate_vto_copy" i ?_
    intro j
    have lane : r ≠ "candidate_vto_copy" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (21 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "candidate_vdiv" i ?_
    intro j
    have lane : r ≠ "candidate_vdiv" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (22 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "candidate_vpow_1" i ?_
    intro j
    have lane : r ≠ "candidate_vpow_1" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (23 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "candidate_vreciprocal" i ?_
    intro j
    have lane : r ≠ "candidate_vreciprocal" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (24 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=64) r "candidate_vmul" i ?_
    intro j
    have lane : r ≠ "candidate_vmul" ∨ i ≠ TileShape.linearIndex [64] (j,PUnit.unit) :=
      outside.2 (25 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_1" i ?_
    intro j
    have lane : r ≠ "candidate_vmul_1" ∨ i ≠ TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (26 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vcat" i ?_
    intro j
    have lane : r ≠ "candidate_vcat" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (27 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vcos" i ?_
    intro j
    have lane : r ≠ "candidate_vcos" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (28 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vmul_3" i ?_
    intro j
    have lane : r ≠ "candidate_vmul_3" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (29 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vsin" i ?_
    intro j
    have lane : r ≠ "candidate_vsin" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (30 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vmul_4" i ?_
    intro j
    have lane : r ≠ "candidate_vmul_4" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (31 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vto_copy_2" i ?_
    intro j
    have lane : r ≠ "candidate_vto_copy_2" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (32 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=16384) r "candidate_vto_copy_3" i ?_
    intro j
    have lane : r ≠ "candidate_vto_copy_3" ∨ i ≠ TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (33 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_7" i ?_
    intro j
    have lane : r ≠ "candidate_vmul_7" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (34 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=262144) r "candidate_vneg_1" i ?_
    intro j
    have lane : r ≠ "candidate_vneg_1" ∨ i ≠ TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (35 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vcat_3" i ?_
    intro j
    have lane : r ≠ "candidate_vcat_3" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (36 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_8" i ?_
    intro j
    have lane : r ≠ "candidate_vmul_8" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (37 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vadd_1" i ?_
    intro j
    have lane : r ≠ "candidate_vadd_1" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (38 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vslice_backward" i ?_
    intro j
    have lane : r ≠ "candidate_vslice_backward" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (39 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "candidate_vadd_2" i ?_
    intro j
    have lane : r ≠ "candidate_vadd_2" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (40 : Fin 41) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=524288) r "out" i ?_
    intro j
    have lane : r ≠ "out" ∨ i ≠ TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane


#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.RopeLayout.Gradient
