import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.IO
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Execution

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_fused_hc_pre_dx_hc8
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 33000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : Capacities bounds := by
  constructor
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "input0" :=
      valid.2.1 (0 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "input1" :=
      valid.2.1 (1 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=2)
    intro i
    have h : TileShape.linearIndex [2] (i,PUnit.unit) < bounds "input2" :=
      valid.2.1 (2 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16)
    intro i
    have h : TileShape.linearIndex [16] (i,PUnit.unit) < bounds "input3" :=
      valid.2.1 (3 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "input4" :=
      valid.2.1 (4 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "input5" :=
      valid.2.1 (5 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (0 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vpow_1" :=
      valid.2.2.2 (1 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmean" :=
      valid.2.2.2 (2 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd" :=
      valid.2.2.2 (3 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vrsqrt" :=
      valid.2.2.2 (4 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmm" :=
      valid.2.2.2 (5 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (6 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_1" :=
      valid.2.2.2 (7 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_1" :=
      valid.2.2.2 (8 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsigmoid" :=
      valid.2.2.2 (9 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_2" :=
      valid.2.2.2 (10 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_2" :=
      valid.2.2.2 (11 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_3" :=
      valid.2.2.2 (12 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsigmoid_1" :=
      valid.2.2.2 (13 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (14 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vmul_5" :=
      valid.2.2.2 (15 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vmul_6" :=
      valid.2.2.2 (16 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsum_2" :=
      valid.2.2.2 (17 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_7" :=
      valid.2.2.2 (18 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsigmoid_backward" :=
      valid.2.2.2 (19 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_8" :=
      valid.2.2.2 (20 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vslice_backward" :=
      valid.2.2.2 (21 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsigmoid_backward_1" :=
      valid.2.2.2 (22 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_9" :=
      valid.2.2.2 (23 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vslice_backward_1" :=
      valid.2.2.2 (24 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vadd_5" :=
      valid.2.2.2 (25 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_10" :=
      valid.2.2.2 (26 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_11" :=
      valid.2.2.2 (27 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vsum_3" :=
      valid.2.2.2 (28 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vmm_1" :=
      valid.2.2.2 (29 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vadd_6" :=
      valid.2.2.2 (30 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vpow_2" :=
      valid.2.2.2 (31 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_12" :=
      valid.2.2.2 (32 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_13" :=
      valid.2.2.2 (33 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vdiv" :=
      valid.2.2.2 (34 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vpow_3" :=
      valid.2.2.2 (35 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vmul_14" :=
      valid.2.2.2 (36 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vmul_15" :=
      valid.2.2.2 (37 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vadd_7" :=
      valid.2.2.2 (38 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "vto_copy_3" :=
      valid.2.2.2 (39 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (40 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vpow_1" :=
      valid.2.2.2 (41 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmean" :=
      valid.2.2.2 (42 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd" :=
      valid.2.2.2 (43 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vrsqrt" :=
      valid.2.2.2 (44 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmm" :=
      valid.2.2.2 (45 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (46 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (47 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_1" :=
      valid.2.2.2 (48 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsigmoid" :=
      valid.2.2.2 (49 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_2" :=
      valid.2.2.2 (50 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_2" :=
      valid.2.2.2 (51 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_3" :=
      valid.2.2.2 (52 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsigmoid_1" :=
      valid.2.2.2 (53 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (54 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vmul_5" :=
      valid.2.2.2 (55 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vmul_6" :=
      valid.2.2.2 (56 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsum_2" :=
      valid.2.2.2 (57 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_7" :=
      valid.2.2.2 (58 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsigmoid_backward" :=
      valid.2.2.2 (59 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_8" :=
      valid.2.2.2 (60 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vslice_backward" :=
      valid.2.2.2 (61 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsigmoid_backward_1" :=
      valid.2.2.2 (62 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_9" :=
      valid.2.2.2 (63 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vslice_backward_1" :=
      valid.2.2.2 (64 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vadd_5" :=
      valid.2.2.2 (65 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_10" :=
      valid.2.2.2 (66 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_11" :=
      valid.2.2.2 (67 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vsum_3" :=
      valid.2.2.2 (68 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vmm_1" :=
      valid.2.2.2 (69 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vadd_6" :=
      valid.2.2.2 (70 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vpow_2" :=
      valid.2.2.2 (71 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_12" :=
      valid.2.2.2 (72 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_13" :=
      valid.2.2.2 (73 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vdiv" :=
      valid.2.2.2 (74 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vpow_3" :=
      valid.2.2.2 (75 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vmul_14" :=
      valid.2.2.2 (76 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vmul_15" :=
      valid.2.2.2 (77 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vadd_7" :=
      valid.2.2.2 (78 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=134217728)
    intro i
    have h : TileShape.linearIndex [134217728] (i,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      valid.2.2.2 (79 : Fin 80) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes41, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=134217728) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vto_copy_3" off ?_
    intro j
    have h : r≠"vto_copy_3" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (39 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vadd_7" off ?_
    intro j
    have h : r≠"vadd_7" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (38 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vmul_15" off ?_
    intro j
    have h : r≠"vmul_15" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (37 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vmul_14" off ?_
    intro j
    have h : r≠"vmul_14" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (36 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vpow_3" off ?_
    intro j
    have h : r≠"vpow_3" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (35 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vdiv" off ?_
    intro j
    have h : r≠"vdiv" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (34 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_13" off ?_
    intro j
    have h : r≠"vmul_13" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (33 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_12" off ?_
    intro j
    have h : r≠"vmul_12" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (32 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vpow_2" off ?_
    intro j
    have h : r≠"vpow_2" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (31 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vadd_6" off ?_
    intro j
    have h : r≠"vadd_6" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (30 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vmm_1" off ?_
    intro j
    have h : r≠"vmm_1" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (29 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vsum_3" off ?_
    intro j
    have h : r≠"vsum_3" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (28 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_11" off ?_
    intro j
    have h : r≠"vmul_11" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (27 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_10" off ?_
    intro j
    have h : r≠"vmul_10" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (26 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vadd_5" off ?_
    intro j
    have h : r≠"vadd_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (25 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vslice_backward_1" off ?_
    intro j
    have h : r≠"vslice_backward_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (24 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_9" off ?_
    intro j
    have h : r≠"vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (23 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsigmoid_backward_1" off ?_
    intro j
    have h : r≠"vsigmoid_backward_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (22 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vslice_backward" off ?_
    intro j
    have h : r≠"vslice_backward" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (21 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_8" off ?_
    intro j
    have h : r≠"vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (20 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsigmoid_backward" off ?_
    intro j
    have h : r≠"vsigmoid_backward" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (19 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_7" off ?_
    intro j
    have h : r≠"vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsum_2" off ?_
    intro j
    have h : r≠"vsum_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (17 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vmul_6" off ?_
    intro j
    have h : r≠"vmul_6" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (16 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vmul_5" off ?_
    intro j
    have h : r≠"vmul_5" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (15 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16777216) r "vto_copy_2" off ?_
    intro j
    have h : r≠"vto_copy_2" ∨ off≠TileShape.linearIndex [16777216] (j,PUnit.unit) :=
      outside.2 (14 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsigmoid_1" off ?_
    intro j
    have h : r≠"vsigmoid_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (13 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_3" off ?_
    intro j
    have h : r≠"vadd_3" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (12 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_2" off ?_
    intro j
    have h : r≠"vmul_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (11 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_2" off ?_
    intro j
    have h : r≠"vadd_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (10 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsigmoid" off ?_
    intro j
    have h : r≠"vsigmoid" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (9 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_1" off ?_
    intro j
    have h : r≠"vadd_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (8 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_1" off ?_
    intro j
    have h : r≠"vmul_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (7 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul" off ?_
    intro j
    have h : r≠"vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (6 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmm" off ?_
    intro j
    have h : r≠"vmm" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (5 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vrsqrt" off ?_
    intro j
    have h : r≠"vrsqrt" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (4 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd" off ?_
    intro j
    have h : r≠"vadd" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (3 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmean" off ?_
    intro j
    have h : r≠"vmean" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (2 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vpow_1" off ?_
    intro j
    have h : r≠"vpow_1" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (1 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "vto_copy" off ?_
    intro j
    have h : r≠"vto_copy" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (0 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes41, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=134217728) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vto_copy_3" off ?_
    intro j
    have h : r≠"candidate_vto_copy_3" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (79 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vadd_7" off ?_
    intro j
    have h : r≠"candidate_vadd_7" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (78 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vmul_15" off ?_
    intro j
    have h : r≠"candidate_vmul_15" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (77 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vmul_14" off ?_
    intro j
    have h : r≠"candidate_vmul_14" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (76 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vpow_3" off ?_
    intro j
    have h : r≠"candidate_vpow_3" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (75 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vdiv" off ?_
    intro j
    have h : r≠"candidate_vdiv" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (74 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_13" off ?_
    intro j
    have h : r≠"candidate_vmul_13" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (73 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_12" off ?_
    intro j
    have h : r≠"candidate_vmul_12" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (72 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vpow_2" off ?_
    intro j
    have h : r≠"candidate_vpow_2" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (71 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vadd_6" off ?_
    intro j
    have h : r≠"candidate_vadd_6" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (70 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vmm_1" off ?_
    intro j
    have h : r≠"candidate_vmm_1" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (69 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vsum_3" off ?_
    intro j
    have h : r≠"candidate_vsum_3" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (68 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_11" off ?_
    intro j
    have h : r≠"candidate_vmul_11" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (67 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_10" off ?_
    intro j
    have h : r≠"candidate_vmul_10" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (66 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vadd_5" off ?_
    intro j
    have h : r≠"candidate_vadd_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (65 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vslice_backward_1" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (64 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_9" off ?_
    intro j
    have h : r≠"candidate_vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (63 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsigmoid_backward_1" off ?_
    intro j
    have h : r≠"candidate_vsigmoid_backward_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (62 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vslice_backward" off ?_
    intro j
    have h : r≠"candidate_vslice_backward" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (61 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_8" off ?_
    intro j
    have h : r≠"candidate_vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (60 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsigmoid_backward" off ?_
    intro j
    have h : r≠"candidate_vsigmoid_backward" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (59 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_7" off ?_
    intro j
    have h : r≠"candidate_vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (58 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsum_2" off ?_
    intro j
    have h : r≠"candidate_vsum_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (57 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vmul_6" off ?_
    intro j
    have h : r≠"candidate_vmul_6" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (56 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vmul_5" off ?_
    intro j
    have h : r≠"candidate_vmul_5" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (55 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16777216) r "candidate_vto_copy_2" off ?_
    intro j
    have h : r≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [16777216] (j,PUnit.unit) :=
      outside.2 (54 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsigmoid_1" off ?_
    intro j
    have h : r≠"candidate_vsigmoid_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (53 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_3" off ?_
    intro j
    have h : r≠"candidate_vadd_3" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (52 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_2" off ?_
    intro j
    have h : r≠"candidate_vmul_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (51 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_2" off ?_
    intro j
    have h : r≠"candidate_vadd_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (50 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsigmoid" off ?_
    intro j
    have h : r≠"candidate_vsigmoid" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (49 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_1" off ?_
    intro j
    have h : r≠"candidate_vadd_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (48 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_1" off ?_
    intro j
    have h : r≠"candidate_vmul_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (47 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul" off ?_
    intro j
    have h : r≠"candidate_vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (46 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmm" off ?_
    intro j
    have h : r≠"candidate_vmm" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (45 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vrsqrt" off ?_
    intro j
    have h : r≠"candidate_vrsqrt" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (44 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd" off ?_
    intro j
    have h : r≠"candidate_vadd" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (43 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmean" off ?_
    intro j
    have h : r≠"candidate_vmean" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (42 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vpow_1" off ?_
    intro j
    have h : r≠"candidate_vpow_1" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (41 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=134217728) r "candidate_vto_copy" off ?_
    intro j
    have h : r≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [134217728] (j,PUnit.unit) :=
      outside.2 (40 : Fin 80) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
