import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.IO
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_dx
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 33000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : Capacities bounds := by
  constructor
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "parameter0" :=
      valid.2.1 (0 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "parameter1" :=
      valid.2.1 (1 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "parameter2" :=
      valid.2.1 (2 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "parameter3" :=
      valid.2.1 (3 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "parameter4" :=
      valid.2.1 (4 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "parameter5" :=
      valid.2.1 (5 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "parameter6" :=
      valid.2.1 (6 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "input0" :=
      valid.2.1 (7 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "input1" :=
      valid.2.1 (8 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (0 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_1" :=
      valid.2.2.2 (1 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd" :=
      valid.2.2.2 (2 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vmul_2" :=
      valid.2.2.2 (3 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "vmul_3" :=
      valid.2.2.2 (4 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_4" :=
      valid.2.2.2 (5 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_1" :=
      valid.2.2.2 (6 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_5" :=
      valid.2.2.2 (7 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_6" :=
      valid.2.2.2 (8 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (9 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vto_copy_1" :=
      valid.2.2.2 (10 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (11 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "vto_copy_3" :=
      valid.2.2.2 (12 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vto_copy_4" :=
      valid.2.2.2 (13 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_5" :=
      valid.2.2.2 (14 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_6" :=
      valid.2.2.2 (15 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmm" :=
      valid.2.2.2 (16 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_16" :=
      valid.2.2.2 (17 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_1" :=
      valid.2.2.2 (18 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmean" :=
      valid.2.2.2 (19 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_2" :=
      valid.2.2.2 (20 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vrsqrt" :=
      valid.2.2.2 (21 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_7" :=
      valid.2.2.2 (22 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_8" :=
      valid.2.2.2 (23 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_17" :=
      valid.2.2.2 (24 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vmm_1" :=
      valid.2.2.2 (25 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "vmm_2" :=
      valid.2.2.2 (26 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_18" :=
      valid.2.2.2 (27 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_2" :=
      valid.2.2.2 (28 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmean_1" :=
      valid.2.2.2 (29 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_3" :=
      valid.2.2.2 (30 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vrsqrt_1" :=
      valid.2.2.2 (31 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_9" :=
      valid.2.2.2 (32 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_10" :=
      valid.2.2.2 (33 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_19" :=
      valid.2.2.2 (34 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_11" :=
      valid.2.2.2 (35 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_12" :=
      valid.2.2.2 (36 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsub" :=
      valid.2.2.2 (37 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_13" :=
      valid.2.2.2 (38 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_14" :=
      valid.2.2.2 (39 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_4" :=
      valid.2.2.2 (40 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vcat" :=
      valid.2.2.2 (41 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_15" :=
      valid.2.2.2 (42 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_16" :=
      valid.2.2.2 (43 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vsub_1" :=
      valid.2.2.2 (44 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_17" :=
      valid.2.2.2 (45 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_18" :=
      valid.2.2.2 (46 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd_5" :=
      valid.2.2.2 (47 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vcat_1" :=
      valid.2.2.2 (48 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vbmm" :=
      valid.2.2.2 (49 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vbmm_1" :=
      valid.2.2.2 (50 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vcat_2" :=
      valid.2.2.2 (51 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vcat_3" :=
      valid.2.2.2 (52 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_20" :=
      valid.2.2.2 (53 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_21" :=
      valid.2.2.2 (54 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_2" :=
      valid.2.2.2 (55 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_19" :=
      valid.2.2.2 (56 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vadd_6" :=
      valid.2.2.2 (57 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vsub_2" :=
      valid.2.2.2 (58 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vgt" :=
      valid.2.2.2 (59 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_2" :=
      valid.2.2.2 (60 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax" :=
      valid.2.2.2 (61 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_22" :=
      valid.2.2.2 (62 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_23" :=
      valid.2.2.2 (63 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_24" :=
      valid.2.2.2 (64 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_4" :=
      valid.2.2.2 (65 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_20" :=
      valid.2.2.2 (66 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vadd_7" :=
      valid.2.2.2 (67 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vsub_3" :=
      valid.2.2.2 (68 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vgt_1" :=
      valid.2.2.2 (69 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_3" :=
      valid.2.2.2 (70 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax_1" :=
      valid.2.2.2 (71 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_25" :=
      valid.2.2.2 (72 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vmm_4" :=
      valid.2.2.2 (73 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_6" :=
      valid.2.2.2 (74 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_7" :=
      valid.2.2.2 (75 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_26" :=
      valid.2.2.2 (76 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax_backward_data" :=
      valid.2.2.2 (77 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_4" :=
      valid.2.2.2 (78 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_21" :=
      valid.2.2.2 (79 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vbmm_8" :=
      valid.2.2.2 (80 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vbmm_9" :=
      valid.2.2.2 (81 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vslice_backward" :=
      valid.2.2.2 (82 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_27" :=
      valid.2.2.2 (83 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vslice_backward_1" :=
      valid.2.2.2 (84 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_28" :=
      valid.2.2.2 (85 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vslice_backward_2" :=
      valid.2.2.2 (86 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_10" :=
      valid.2.2.2 (87 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_11" :=
      valid.2.2.2 (88 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_29" :=
      valid.2.2.2 (89 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax_backward_data_1" :=
      valid.2.2.2 (90 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_5" :=
      valid.2.2.2 (91 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_22" :=
      valid.2.2.2 (92 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vbmm_12" :=
      valid.2.2.2 (93 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vbmm_13" :=
      valid.2.2.2 (94 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vslice_backward_3" :=
      valid.2.2.2 (95 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vadd_8" :=
      valid.2.2.2 (96 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_30" :=
      valid.2.2.2 (97 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vslice_backward_4" :=
      valid.2.2.2 (98 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vadd_9" :=
      valid.2.2.2 (99 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_31" :=
      valid.2.2.2 (100 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vslice_backward_5" :=
      valid.2.2.2 (101 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vadd_10" :=
      valid.2.2.2 (102 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vsum_1" :=
      valid.2.2.2 (103 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm_14" :=
      valid.2.2.2 (104 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm_15" :=
      valid.2.2.2 (105 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_11" :=
      valid.2.2.2 (106 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vselect_backward" :=
      valid.2.2.2 (107 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_23" :=
      valid.2.2.2 (108 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_24" :=
      valid.2.2.2 (109 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vneg" :=
      valid.2.2.2 (110 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_25" :=
      valid.2.2.2 (111 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd_12" :=
      valid.2.2.2 (112 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_26" :=
      valid.2.2.2 (113 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd_13" :=
      valid.2.2.2 (114 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_27" :=
      valid.2.2.2 (115 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_28" :=
      valid.2.2.2 (116 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vneg_1" :=
      valid.2.2.2 (117 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_29" :=
      valid.2.2.2 (118 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_14" :=
      valid.2.2.2 (119 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_30" :=
      valid.2.2.2 (120 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_15" :=
      valid.2.2.2 (121 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vslice_backward_6" :=
      valid.2.2.2 (122 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vslice_backward_7" :=
      valid.2.2.2 (123 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vadd_16" :=
      valid.2.2.2 (124 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vslice_backward_8" :=
      valid.2.2.2 (125 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vslice_backward_9" :=
      valid.2.2.2 (126 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vadd_17" :=
      valid.2.2.2 (127 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vcat_5" :=
      valid.2.2.2 (128 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_32" :=
      valid.2.2.2 (129 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_31" :=
      valid.2.2.2 (130 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_32" :=
      valid.2.2.2 (131 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_33" :=
      valid.2.2.2 (132 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vsum_2" :=
      valid.2.2.2 (133 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vpow_3" :=
      valid.2.2.2 (134 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_34" :=
      valid.2.2.2 (135 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_35" :=
      valid.2.2.2 (136 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vdiv" :=
      valid.2.2.2 (137 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_4" :=
      valid.2.2.2 (138 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_36" :=
      valid.2.2.2 (139 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_37" :=
      valid.2.2.2 (140 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_18" :=
      valid.2.2.2 (141 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_33" :=
      valid.2.2.2 (142 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "vcat_6" :=
      valid.2.2.2 (143 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmm_5" :=
      valid.2.2.2 (144 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmm_6" :=
      valid.2.2.2 (145 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_34" :=
      valid.2.2.2 (146 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_38" :=
      valid.2.2.2 (147 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_39" :=
      valid.2.2.2 (148 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_40" :=
      valid.2.2.2 (149 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vsum_3" :=
      valid.2.2.2 (150 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vpow_5" :=
      valid.2.2.2 (151 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_41" :=
      valid.2.2.2 (152 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_42" :=
      valid.2.2.2 (153 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vdiv_1" :=
      valid.2.2.2 (154 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_6" :=
      valid.2.2.2 (155 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_43" :=
      valid.2.2.2 (156 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_44" :=
      valid.2.2.2 (157 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_19" :=
      valid.2.2.2 (158 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_35" :=
      valid.2.2.2 (159 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmm_7" :=
      valid.2.2.2 (160 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vadd_20" :=
      valid.2.2.2 (161 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (162 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (163 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd" :=
      valid.2.2.2 (164 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vmul_2" :=
      valid.2.2.2 (165 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "candidate_vmul_3" :=
      valid.2.2.2 (166 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_4" :=
      valid.2.2.2 (167 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_1" :=
      valid.2.2.2 (168 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_5" :=
      valid.2.2.2 (169 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_6" :=
      valid.2.2.2 (170 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (171 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vto_copy_1" :=
      valid.2.2.2 (172 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (173 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      valid.2.2.2 (174 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vto_copy_4" :=
      valid.2.2.2 (175 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_5" :=
      valid.2.2.2 (176 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_6" :=
      valid.2.2.2 (177 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmm" :=
      valid.2.2.2 (178 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_16" :=
      valid.2.2.2 (179 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_1" :=
      valid.2.2.2 (180 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmean" :=
      valid.2.2.2 (181 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_2" :=
      valid.2.2.2 (182 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vrsqrt" :=
      valid.2.2.2 (183 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_7" :=
      valid.2.2.2 (184 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_8" :=
      valid.2.2.2 (185 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_17" :=
      valid.2.2.2 (186 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vmm_1" :=
      valid.2.2.2 (187 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "candidate_vmm_2" :=
      valid.2.2.2 (188 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_18" :=
      valid.2.2.2 (189 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_2" :=
      valid.2.2.2 (190 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmean_1" :=
      valid.2.2.2 (191 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_3" :=
      valid.2.2.2 (192 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vrsqrt_1" :=
      valid.2.2.2 (193 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_9" :=
      valid.2.2.2 (194 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_10" :=
      valid.2.2.2 (195 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_19" :=
      valid.2.2.2 (196 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_11" :=
      valid.2.2.2 (197 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_12" :=
      valid.2.2.2 (198 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsub" :=
      valid.2.2.2 (199 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_13" :=
      valid.2.2.2 (200 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_14" :=
      valid.2.2.2 (201 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_4" :=
      valid.2.2.2 (202 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vcat" :=
      valid.2.2.2 (203 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_15" :=
      valid.2.2.2 (204 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_16" :=
      valid.2.2.2 (205 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vsub_1" :=
      valid.2.2.2 (206 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_17" :=
      valid.2.2.2 (207 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_18" :=
      valid.2.2.2 (208 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd_5" :=
      valid.2.2.2 (209 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vcat_1" :=
      valid.2.2.2 (210 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vbmm" :=
      valid.2.2.2 (211 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vbmm_1" :=
      valid.2.2.2 (212 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vcat_2" :=
      valid.2.2.2 (213 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vcat_3" :=
      valid.2.2.2 (214 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_20" :=
      valid.2.2.2 (215 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_21" :=
      valid.2.2.2 (216 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_2" :=
      valid.2.2.2 (217 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_19" :=
      valid.2.2.2 (218 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vadd_6" :=
      valid.2.2.2 (219 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vsub_2" :=
      valid.2.2.2 (220 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vgt" :=
      valid.2.2.2 (221 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_2" :=
      valid.2.2.2 (222 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax" :=
      valid.2.2.2 (223 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_22" :=
      valid.2.2.2 (224 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_23" :=
      valid.2.2.2 (225 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_24" :=
      valid.2.2.2 (226 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_4" :=
      valid.2.2.2 (227 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_20" :=
      valid.2.2.2 (228 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vadd_7" :=
      valid.2.2.2 (229 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vsub_3" :=
      valid.2.2.2 (230 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vgt_1" :=
      valid.2.2.2 (231 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_3" :=
      valid.2.2.2 (232 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax_1" :=
      valid.2.2.2 (233 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_25" :=
      valid.2.2.2 (234 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vmm_4" :=
      valid.2.2.2 (235 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_6" :=
      valid.2.2.2 (236 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_7" :=
      valid.2.2.2 (237 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_26" :=
      valid.2.2.2 (238 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax_backward_data" :=
      valid.2.2.2 (239 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_4" :=
      valid.2.2.2 (240 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_21" :=
      valid.2.2.2 (241 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vbmm_8" :=
      valid.2.2.2 (242 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vbmm_9" :=
      valid.2.2.2 (243 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vslice_backward" :=
      valid.2.2.2 (244 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_27" :=
      valid.2.2.2 (245 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vslice_backward_1" :=
      valid.2.2.2 (246 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_28" :=
      valid.2.2.2 (247 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vslice_backward_2" :=
      valid.2.2.2 (248 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_10" :=
      valid.2.2.2 (249 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_11" :=
      valid.2.2.2 (250 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_29" :=
      valid.2.2.2 (251 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax_backward_data_1" :=
      valid.2.2.2 (252 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_5" :=
      valid.2.2.2 (253 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_22" :=
      valid.2.2.2 (254 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vbmm_12" :=
      valid.2.2.2 (255 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vbmm_13" :=
      valid.2.2.2 (256 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vslice_backward_3" :=
      valid.2.2.2 (257 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vadd_8" :=
      valid.2.2.2 (258 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_30" :=
      valid.2.2.2 (259 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vslice_backward_4" :=
      valid.2.2.2 (260 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vadd_9" :=
      valid.2.2.2 (261 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_31" :=
      valid.2.2.2 (262 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vslice_backward_5" :=
      valid.2.2.2 (263 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vadd_10" :=
      valid.2.2.2 (264 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vsum_1" :=
      valid.2.2.2 (265 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm_14" :=
      valid.2.2.2 (266 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm_15" :=
      valid.2.2.2 (267 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_11" :=
      valid.2.2.2 (268 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vselect_backward" :=
      valid.2.2.2 (269 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_23" :=
      valid.2.2.2 (270 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_24" :=
      valid.2.2.2 (271 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vneg" :=
      valid.2.2.2 (272 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_25" :=
      valid.2.2.2 (273 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd_12" :=
      valid.2.2.2 (274 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_26" :=
      valid.2.2.2 (275 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd_13" :=
      valid.2.2.2 (276 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_27" :=
      valid.2.2.2 (277 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_28" :=
      valid.2.2.2 (278 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vneg_1" :=
      valid.2.2.2 (279 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_29" :=
      valid.2.2.2 (280 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_14" :=
      valid.2.2.2 (281 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_30" :=
      valid.2.2.2 (282 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_15" :=
      valid.2.2.2 (283 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vslice_backward_6" :=
      valid.2.2.2 (284 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vslice_backward_7" :=
      valid.2.2.2 (285 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vadd_16" :=
      valid.2.2.2 (286 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vslice_backward_8" :=
      valid.2.2.2 (287 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vslice_backward_9" :=
      valid.2.2.2 (288 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vadd_17" :=
      valid.2.2.2 (289 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vcat_5" :=
      valid.2.2.2 (290 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_32" :=
      valid.2.2.2 (291 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_31" :=
      valid.2.2.2 (292 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_32" :=
      valid.2.2.2 (293 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_33" :=
      valid.2.2.2 (294 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vsum_2" :=
      valid.2.2.2 (295 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vpow_3" :=
      valid.2.2.2 (296 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_34" :=
      valid.2.2.2 (297 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_35" :=
      valid.2.2.2 (298 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vdiv" :=
      valid.2.2.2 (299 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_4" :=
      valid.2.2.2 (300 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_36" :=
      valid.2.2.2 (301 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_37" :=
      valid.2.2.2 (302 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_18" :=
      valid.2.2.2 (303 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_33" :=
      valid.2.2.2 (304 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "candidate_vcat_6" :=
      valid.2.2.2 (305 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmm_5" :=
      valid.2.2.2 (306 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmm_6" :=
      valid.2.2.2 (307 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_34" :=
      valid.2.2.2 (308 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_38" :=
      valid.2.2.2 (309 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_39" :=
      valid.2.2.2 (310 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_40" :=
      valid.2.2.2 (311 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vsum_3" :=
      valid.2.2.2 (312 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vpow_5" :=
      valid.2.2.2 (313 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_41" :=
      valid.2.2.2 (314 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_42" :=
      valid.2.2.2 (315 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vdiv_1" :=
      valid.2.2.2 (316 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_6" :=
      valid.2.2.2 (317 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_43" :=
      valid.2.2.2 (318 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_44" :=
      valid.2.2.2 (319 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_19" :=
      valid.2.2.2 (320 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_35" :=
      valid.2.2.2 (321 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmm_7" :=
      valid.2.2.2 (322 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vadd_20" :=
      valid.2.2.2 (323 : Fin 324) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes163, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, writes42, writes43, writes44, writes45, writes46, writes47, writes48, writes49, writes50, writes51, writes52, writes53, writes54, writes55, writes56, writes57, writes58, writes59, writes60, writes61, writes62, writes63, writes64, writes65, writes66, writes67, writes68, writes69, writes70, writes71, writes72, writes73, writes74, writes75, writes76, writes77, writes78, writes79, writes80, writes81, writes82, writes83, writes84, writes85, writes86, writes87, writes88, writes89, writes90, writes91, writes92, writes93, writes94, writes95, writes96, writes97, writes98, writes99, writes100, writes101, writes102, writes103, writes104, writes105, writes106, writes107, writes108, writes109, writes110, writes111, writes112, writes113, writes114, writes115, writes116, writes117, writes118, writes119, writes120, writes121, writes122, writes123, writes124, writes125, writes126, writes127, writes128, writes129, writes130, writes131, writes132, writes133, writes134, writes135, writes136, writes137, writes138, writes139, writes140, writes141, writes142, writes143, writes144, writes145, writes146, writes147, writes148, writes149, writes150, writes151, writes152, writes153, writes154, writes155, writes156, writes157, writes158, writes159, writes160, writes161, writes162, writes163, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40, written41, written42, written43, written44, written45, written46, written47, written48, written49, written50, written51, written52, written53, written54, written55, written56, written57, written58, written59, written60, written61, written62, written63, written64, written65, written66, written67, written68, written69, written70, written71, written72, written73, written74, written75, written76, written77, written78, written79, written80, written81, written82, written83, written84, written85, written86, written87, written88, written89, written90, written91, written92, written93, written94, written95, written96, written97, written98, written99, written100, written101, written102, written103, written104, written105, written106, written107, written108, written109, written110, written111, written112, written113, written114, written115, written116, written117, written118, written119, written120, written121, written122, written123, written124, written125, written126, written127, written128, written129, written130, written131, written132, written133, written134, written135, written136, written137, written138, written139, written140, written141, written142, written143, written144, written145, written146, written147, written148, written149, written150, written151, written152, written153, written154, written155, written156, written157, written158, written159, written160, written161, written162,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=131072) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vadd_20" off ?_
    intro j
    have h : r≠"vadd_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (161 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmm_7" off ?_
    intro j
    have h : r≠"vmm_7" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (160 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_35" off ?_
    intro j
    have h : r≠"vto_copy_35" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (159 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_19" off ?_
    intro j
    have h : r≠"vadd_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (158 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_44" off ?_
    intro j
    have h : r≠"vmul_44" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (157 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_43" off ?_
    intro j
    have h : r≠"vmul_43" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (156 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_6" off ?_
    intro j
    have h : r≠"vpow_6" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (155 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vdiv_1" off ?_
    intro j
    have h : r≠"vdiv_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (154 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_42" off ?_
    intro j
    have h : r≠"vmul_42" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (153 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_41" off ?_
    intro j
    have h : r≠"vmul_41" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (152 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vpow_5" off ?_
    intro j
    have h : r≠"vpow_5" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (151 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vsum_3" off ?_
    intro j
    have h : r≠"vsum_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (150 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_40" off ?_
    intro j
    have h : r≠"vmul_40" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (149 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_39" off ?_
    intro j
    have h : r≠"vmul_39" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (148 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_38" off ?_
    intro j
    have h : r≠"vmul_38" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (147 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_34" off ?_
    intro j
    have h : r≠"vto_copy_34" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (146 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmm_6" off ?_
    intro j
    have h : r≠"vmm_6" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (145 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmm_5" off ?_
    intro j
    have h : r≠"vmm_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (144 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "vcat_6" off ?_
    intro j
    have h : r≠"vcat_6" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (143 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_33" off ?_
    intro j
    have h : r≠"vto_copy_33" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (142 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_18" off ?_
    intro j
    have h : r≠"vadd_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (141 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_37" off ?_
    intro j
    have h : r≠"vmul_37" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (140 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_36" off ?_
    intro j
    have h : r≠"vmul_36" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (139 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_4" off ?_
    intro j
    have h : r≠"vpow_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (138 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vdiv" off ?_
    intro j
    have h : r≠"vdiv" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (137 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_35" off ?_
    intro j
    have h : r≠"vmul_35" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (136 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_34" off ?_
    intro j
    have h : r≠"vmul_34" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (135 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vpow_3" off ?_
    intro j
    have h : r≠"vpow_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (134 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vsum_2" off ?_
    intro j
    have h : r≠"vsum_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (133 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_33" off ?_
    intro j
    have h : r≠"vmul_33" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (132 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_32" off ?_
    intro j
    have h : r≠"vmul_32" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (131 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_31" off ?_
    intro j
    have h : r≠"vmul_31" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (130 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_32" off ?_
    intro j
    have h : r≠"vto_copy_32" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (129 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vcat_5" off ?_
    intro j
    have h : r≠"vcat_5" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (128 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vadd_17" off ?_
    intro j
    have h : r≠"vadd_17" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (127 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vslice_backward_9" off ?_
    intro j
    have h : r≠"vslice_backward_9" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (126 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vslice_backward_8" off ?_
    intro j
    have h : r≠"vslice_backward_8" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (125 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vadd_16" off ?_
    intro j
    have h : r≠"vadd_16" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (124 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vslice_backward_7" off ?_
    intro j
    have h : r≠"vslice_backward_7" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (123 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vslice_backward_6" off ?_
    intro j
    have h : r≠"vslice_backward_6" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (122 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_15" off ?_
    intro j
    have h : r≠"vadd_15" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (121 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_30" off ?_
    intro j
    have h : r≠"vmul_30" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (120 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_14" off ?_
    intro j
    have h : r≠"vadd_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (119 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_29" off ?_
    intro j
    have h : r≠"vmul_29" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (118 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vneg_1" off ?_
    intro j
    have h : r≠"vneg_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (117 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_28" off ?_
    intro j
    have h : r≠"vmul_28" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (116 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_27" off ?_
    intro j
    have h : r≠"vmul_27" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (115 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd_13" off ?_
    intro j
    have h : r≠"vadd_13" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (114 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_26" off ?_
    intro j
    have h : r≠"vmul_26" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (113 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd_12" off ?_
    intro j
    have h : r≠"vadd_12" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (112 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_25" off ?_
    intro j
    have h : r≠"vmul_25" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (111 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vneg" off ?_
    intro j
    have h : r≠"vneg" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (110 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_24" off ?_
    intro j
    have h : r≠"vmul_24" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (109 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_23" off ?_
    intro j
    have h : r≠"vmul_23" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (108 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vselect_backward" off ?_
    intro j
    have h : r≠"vselect_backward" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (107 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_11" off ?_
    intro j
    have h : r≠"vadd_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (106 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm_15" off ?_
    intro j
    have h : r≠"vbmm_15" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (105 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm_14" off ?_
    intro j
    have h : r≠"vbmm_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (104 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vsum_1" off ?_
    intro j
    have h : r≠"vsum_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (103 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vadd_10" off ?_
    intro j
    have h : r≠"vadd_10" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (102 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vslice_backward_5" off ?_
    intro j
    have h : r≠"vslice_backward_5" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (101 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_31" off ?_
    intro j
    have h : r≠"vto_copy_31" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (100 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vadd_9" off ?_
    intro j
    have h : r≠"vadd_9" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (99 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vslice_backward_4" off ?_
    intro j
    have h : r≠"vslice_backward_4" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (98 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_30" off ?_
    intro j
    have h : r≠"vto_copy_30" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (97 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vadd_8" off ?_
    intro j
    have h : r≠"vadd_8" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (96 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vslice_backward_3" off ?_
    intro j
    have h : r≠"vslice_backward_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (95 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vbmm_13" off ?_
    intro j
    have h : r≠"vbmm_13" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (94 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vbmm_12" off ?_
    intro j
    have h : r≠"vbmm_12" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (93 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_22" off ?_
    intro j
    have h : r≠"vmul_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (92 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_5" off ?_
    intro j
    have h : r≠"vmasked_fill_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (91 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax_backward_data_1" off ?_
    intro j
    have h : r≠"vsoftmax_backward_data_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (90 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_29" off ?_
    intro j
    have h : r≠"vto_copy_29" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (89 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_11" off ?_
    intro j
    have h : r≠"vbmm_11" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (88 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_10" off ?_
    intro j
    have h : r≠"vbmm_10" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (87 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vslice_backward_2" off ?_
    intro j
    have h : r≠"vslice_backward_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (86 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_28" off ?_
    intro j
    have h : r≠"vto_copy_28" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (85 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vslice_backward_1" off ?_
    intro j
    have h : r≠"vslice_backward_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (84 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_27" off ?_
    intro j
    have h : r≠"vto_copy_27" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (83 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vslice_backward" off ?_
    intro j
    have h : r≠"vslice_backward" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (82 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vbmm_9" off ?_
    intro j
    have h : r≠"vbmm_9" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (81 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vbmm_8" off ?_
    intro j
    have h : r≠"vbmm_8" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (80 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_21" off ?_
    intro j
    have h : r≠"vmul_21" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (79 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_4" off ?_
    intro j
    have h : r≠"vmasked_fill_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (78 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax_backward_data" off ?_
    intro j
    have h : r≠"vsoftmax_backward_data" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (77 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_26" off ?_
    intro j
    have h : r≠"vto_copy_26" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (76 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_7" off ?_
    intro j
    have h : r≠"vbmm_7" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (75 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_6" off ?_
    intro j
    have h : r≠"vbmm_6" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (74 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vmm_4" off ?_
    intro j
    have h : r≠"vmm_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (73 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_25" off ?_
    intro j
    have h : r≠"vto_copy_25" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (72 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax_1" off ?_
    intro j
    have h : r≠"vsoftmax_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (71 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_3" off ?_
    intro j
    have h : r≠"vmasked_fill_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (70 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vgt_1" off ?_
    intro j
    have h : r≠"vgt_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (69 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vsub_3" off ?_
    intro j
    have h : r≠"vsub_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (68 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vadd_7" off ?_
    intro j
    have h : r≠"vadd_7" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (67 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_20" off ?_
    intro j
    have h : r≠"vmul_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (66 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_4" off ?_
    intro j
    have h : r≠"vbmm_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (65 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_24" off ?_
    intro j
    have h : r≠"vto_copy_24" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (64 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_23" off ?_
    intro j
    have h : r≠"vto_copy_23" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (63 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_22" off ?_
    intro j
    have h : r≠"vto_copy_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (62 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax" off ?_
    intro j
    have h : r≠"vsoftmax" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (61 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_2" off ?_
    intro j
    have h : r≠"vmasked_fill_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (60 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vgt" off ?_
    intro j
    have h : r≠"vgt" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (59 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vsub_2" off ?_
    intro j
    have h : r≠"vsub_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (58 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vadd_6" off ?_
    intro j
    have h : r≠"vadd_6" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (57 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_19" off ?_
    intro j
    have h : r≠"vmul_19" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (56 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_2" off ?_
    intro j
    have h : r≠"vbmm_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (55 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_21" off ?_
    intro j
    have h : r≠"vto_copy_21" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (54 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_20" off ?_
    intro j
    have h : r≠"vto_copy_20" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (53 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vcat_3" off ?_
    intro j
    have h : r≠"vcat_3" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (52 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vcat_2" off ?_
    intro j
    have h : r≠"vcat_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (51 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vbmm_1" off ?_
    intro j
    have h : r≠"vbmm_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (50 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vbmm" off ?_
    intro j
    have h : r≠"vbmm" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (49 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vcat_1" off ?_
    intro j
    have h : r≠"vcat_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (48 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd_5" off ?_
    intro j
    have h : r≠"vadd_5" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (47 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_18" off ?_
    intro j
    have h : r≠"vmul_18" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (46 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_17" off ?_
    intro j
    have h : r≠"vmul_17" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (45 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vsub_1" off ?_
    intro j
    have h : r≠"vsub_1" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (44 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_16" off ?_
    intro j
    have h : r≠"vmul_16" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (43 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_15" off ?_
    intro j
    have h : r≠"vmul_15" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (42 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vcat" off ?_
    intro j
    have h : r≠"vcat" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (41 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_4" off ?_
    intro j
    have h : r≠"vadd_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (40 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_14" off ?_
    intro j
    have h : r≠"vmul_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (39 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_13" off ?_
    intro j
    have h : r≠"vmul_13" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (38 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsub" off ?_
    intro j
    have h : r≠"vsub" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (37 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_12" off ?_
    intro j
    have h : r≠"vmul_12" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (36 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_11" off ?_
    intro j
    have h : r≠"vmul_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (35 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_19" off ?_
    intro j
    have h : r≠"vto_copy_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (34 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_10" off ?_
    intro j
    have h : r≠"vmul_10" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (33 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_9" off ?_
    intro j
    have h : r≠"vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (32 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vrsqrt_1" off ?_
    intro j
    have h : r≠"vrsqrt_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (31 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_3" off ?_
    intro j
    have h : r≠"vadd_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (30 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmean_1" off ?_
    intro j
    have h : r≠"vmean_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (29 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_2" off ?_
    intro j
    have h : r≠"vpow_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (28 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_18" off ?_
    intro j
    have h : r≠"vto_copy_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (27 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "vmm_2" off ?_
    intro j
    have h : r≠"vmm_2" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (26 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vmm_1" off ?_
    intro j
    have h : r≠"vmm_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (25 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_17" off ?_
    intro j
    have h : r≠"vto_copy_17" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (24 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_8" off ?_
    intro j
    have h : r≠"vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (23 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_7" off ?_
    intro j
    have h : r≠"vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (22 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vrsqrt" off ?_
    intro j
    have h : r≠"vrsqrt" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (21 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_2" off ?_
    intro j
    have h : r≠"vadd_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (20 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmean" off ?_
    intro j
    have h : r≠"vmean" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (19 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_1" off ?_
    intro j
    have h : r≠"vpow_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_16" off ?_
    intro j
    have h : r≠"vto_copy_16" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (17 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmm" off ?_
    intro j
    have h : r≠"vmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (16 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vto_copy_6" off ?_
    intro j
    have h : r≠"vto_copy_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (15 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vto_copy_5" off ?_
    intro j
    have h : r≠"vto_copy_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (14 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vto_copy_4" off ?_
    intro j
    have h : r≠"vto_copy_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (13 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "vto_copy_3" off ?_
    intro j
    have h : r≠"vto_copy_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (12 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vto_copy_2" off ?_
    intro j
    have h : r≠"vto_copy_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (11 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vto_copy_1" off ?_
    intro j
    have h : r≠"vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (10 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy" off ?_
    intro j
    have h : r≠"vto_copy" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (9 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vmul_6" off ?_
    intro j
    have h : r≠"vmul_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (8 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vmul_5" off ?_
    intro j
    have h : r≠"vmul_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (7 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_1" off ?_
    intro j
    have h : r≠"vadd_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (6 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_4" off ?_
    intro j
    have h : r≠"vmul_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (5 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "vmul_3" off ?_
    intro j
    have h : r≠"vmul_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (4 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vmul_2" off ?_
    intro j
    have h : r≠"vmul_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (3 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd" off ?_
    intro j
    have h : r≠"vadd" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (2 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_1" off ?_
    intro j
    have h : r≠"vmul_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (1 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul" off ?_
    intro j
    have h : r≠"vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (0 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes163, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, writes42, writes43, writes44, writes45, writes46, writes47, writes48, writes49, writes50, writes51, writes52, writes53, writes54, writes55, writes56, writes57, writes58, writes59, writes60, writes61, writes62, writes63, writes64, writes65, writes66, writes67, writes68, writes69, writes70, writes71, writes72, writes73, writes74, writes75, writes76, writes77, writes78, writes79, writes80, writes81, writes82, writes83, writes84, writes85, writes86, writes87, writes88, writes89, writes90, writes91, writes92, writes93, writes94, writes95, writes96, writes97, writes98, writes99, writes100, writes101, writes102, writes103, writes104, writes105, writes106, writes107, writes108, writes109, writes110, writes111, writes112, writes113, writes114, writes115, writes116, writes117, writes118, writes119, writes120, writes121, writes122, writes123, writes124, writes125, writes126, writes127, writes128, writes129, writes130, writes131, writes132, writes133, writes134, writes135, writes136, writes137, writes138, writes139, writes140, writes141, writes142, writes143, writes144, writes145, writes146, writes147, writes148, writes149, writes150, writes151, writes152, writes153, writes154, writes155, writes156, writes157, writes158, writes159, writes160, writes161, writes162, writes163, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40, written41, written42, written43, written44, written45, written46, written47, written48, written49, written50, written51, written52, written53, written54, written55, written56, written57, written58, written59, written60, written61, written62, written63, written64, written65, written66, written67, written68, written69, written70, written71, written72, written73, written74, written75, written76, written77, written78, written79, written80, written81, written82, written83, written84, written85, written86, written87, written88, written89, written90, written91, written92, written93, written94, written95, written96, written97, written98, written99, written100, written101, written102, written103, written104, written105, written106, written107, written108, written109, written110, written111, written112, written113, written114, written115, written116, written117, written118, written119, written120, written121, written122, written123, written124, written125, written126, written127, written128, written129, written130, written131, written132, written133, written134, written135, written136, written137, written138, written139, written140, written141, written142, written143, written144, written145, written146, written147, written148, written149, written150, written151, written152, written153, written154, written155, written156, written157, written158, written159, written160, written161, written162,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=131072) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vadd_20" off ?_
    intro j
    have h : r≠"candidate_vadd_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (323 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmm_7" off ?_
    intro j
    have h : r≠"candidate_vmm_7" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (322 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_35" off ?_
    intro j
    have h : r≠"candidate_vto_copy_35" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (321 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_19" off ?_
    intro j
    have h : r≠"candidate_vadd_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (320 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_44" off ?_
    intro j
    have h : r≠"candidate_vmul_44" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (319 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_43" off ?_
    intro j
    have h : r≠"candidate_vmul_43" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (318 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_6" off ?_
    intro j
    have h : r≠"candidate_vpow_6" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (317 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vdiv_1" off ?_
    intro j
    have h : r≠"candidate_vdiv_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (316 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_42" off ?_
    intro j
    have h : r≠"candidate_vmul_42" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (315 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_41" off ?_
    intro j
    have h : r≠"candidate_vmul_41" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (314 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vpow_5" off ?_
    intro j
    have h : r≠"candidate_vpow_5" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (313 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vsum_3" off ?_
    intro j
    have h : r≠"candidate_vsum_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (312 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_40" off ?_
    intro j
    have h : r≠"candidate_vmul_40" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (311 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_39" off ?_
    intro j
    have h : r≠"candidate_vmul_39" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (310 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_38" off ?_
    intro j
    have h : r≠"candidate_vmul_38" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (309 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_34" off ?_
    intro j
    have h : r≠"candidate_vto_copy_34" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (308 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmm_6" off ?_
    intro j
    have h : r≠"candidate_vmm_6" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (307 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmm_5" off ?_
    intro j
    have h : r≠"candidate_vmm_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (306 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "candidate_vcat_6" off ?_
    intro j
    have h : r≠"candidate_vcat_6" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (305 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_33" off ?_
    intro j
    have h : r≠"candidate_vto_copy_33" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (304 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_18" off ?_
    intro j
    have h : r≠"candidate_vadd_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (303 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_37" off ?_
    intro j
    have h : r≠"candidate_vmul_37" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (302 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_36" off ?_
    intro j
    have h : r≠"candidate_vmul_36" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (301 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_4" off ?_
    intro j
    have h : r≠"candidate_vpow_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (300 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vdiv" off ?_
    intro j
    have h : r≠"candidate_vdiv" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (299 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_35" off ?_
    intro j
    have h : r≠"candidate_vmul_35" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (298 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_34" off ?_
    intro j
    have h : r≠"candidate_vmul_34" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (297 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vpow_3" off ?_
    intro j
    have h : r≠"candidate_vpow_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (296 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vsum_2" off ?_
    intro j
    have h : r≠"candidate_vsum_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (295 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_33" off ?_
    intro j
    have h : r≠"candidate_vmul_33" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (294 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_32" off ?_
    intro j
    have h : r≠"candidate_vmul_32" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (293 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_31" off ?_
    intro j
    have h : r≠"candidate_vmul_31" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (292 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_32" off ?_
    intro j
    have h : r≠"candidate_vto_copy_32" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (291 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vcat_5" off ?_
    intro j
    have h : r≠"candidate_vcat_5" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (290 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vadd_17" off ?_
    intro j
    have h : r≠"candidate_vadd_17" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (289 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vslice_backward_9" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_9" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (288 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vslice_backward_8" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_8" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (287 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vadd_16" off ?_
    intro j
    have h : r≠"candidate_vadd_16" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (286 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vslice_backward_7" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_7" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (285 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vslice_backward_6" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_6" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (284 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_15" off ?_
    intro j
    have h : r≠"candidate_vadd_15" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (283 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_30" off ?_
    intro j
    have h : r≠"candidate_vmul_30" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (282 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_14" off ?_
    intro j
    have h : r≠"candidate_vadd_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (281 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_29" off ?_
    intro j
    have h : r≠"candidate_vmul_29" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (280 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vneg_1" off ?_
    intro j
    have h : r≠"candidate_vneg_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (279 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_28" off ?_
    intro j
    have h : r≠"candidate_vmul_28" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (278 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_27" off ?_
    intro j
    have h : r≠"candidate_vmul_27" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (277 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd_13" off ?_
    intro j
    have h : r≠"candidate_vadd_13" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (276 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_26" off ?_
    intro j
    have h : r≠"candidate_vmul_26" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (275 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd_12" off ?_
    intro j
    have h : r≠"candidate_vadd_12" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (274 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_25" off ?_
    intro j
    have h : r≠"candidate_vmul_25" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (273 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vneg" off ?_
    intro j
    have h : r≠"candidate_vneg" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (272 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_24" off ?_
    intro j
    have h : r≠"candidate_vmul_24" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (271 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_23" off ?_
    intro j
    have h : r≠"candidate_vmul_23" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (270 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vselect_backward" off ?_
    intro j
    have h : r≠"candidate_vselect_backward" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (269 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_11" off ?_
    intro j
    have h : r≠"candidate_vadd_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (268 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm_15" off ?_
    intro j
    have h : r≠"candidate_vbmm_15" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (267 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm_14" off ?_
    intro j
    have h : r≠"candidate_vbmm_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (266 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vsum_1" off ?_
    intro j
    have h : r≠"candidate_vsum_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (265 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vadd_10" off ?_
    intro j
    have h : r≠"candidate_vadd_10" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (264 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vslice_backward_5" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_5" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (263 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_31" off ?_
    intro j
    have h : r≠"candidate_vto_copy_31" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (262 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vadd_9" off ?_
    intro j
    have h : r≠"candidate_vadd_9" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (261 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vslice_backward_4" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_4" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (260 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_30" off ?_
    intro j
    have h : r≠"candidate_vto_copy_30" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (259 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vadd_8" off ?_
    intro j
    have h : r≠"candidate_vadd_8" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (258 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vslice_backward_3" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (257 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vbmm_13" off ?_
    intro j
    have h : r≠"candidate_vbmm_13" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (256 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vbmm_12" off ?_
    intro j
    have h : r≠"candidate_vbmm_12" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (255 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_22" off ?_
    intro j
    have h : r≠"candidate_vmul_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (254 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_5" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (253 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax_backward_data_1" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_backward_data_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (252 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_29" off ?_
    intro j
    have h : r≠"candidate_vto_copy_29" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (251 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_11" off ?_
    intro j
    have h : r≠"candidate_vbmm_11" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (250 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_10" off ?_
    intro j
    have h : r≠"candidate_vbmm_10" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (249 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vslice_backward_2" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (248 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_28" off ?_
    intro j
    have h : r≠"candidate_vto_copy_28" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (247 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vslice_backward_1" off ?_
    intro j
    have h : r≠"candidate_vslice_backward_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (246 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_27" off ?_
    intro j
    have h : r≠"candidate_vto_copy_27" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (245 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vslice_backward" off ?_
    intro j
    have h : r≠"candidate_vslice_backward" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (244 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vbmm_9" off ?_
    intro j
    have h : r≠"candidate_vbmm_9" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (243 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vbmm_8" off ?_
    intro j
    have h : r≠"candidate_vbmm_8" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (242 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_21" off ?_
    intro j
    have h : r≠"candidate_vmul_21" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (241 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_4" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (240 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax_backward_data" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_backward_data" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (239 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_26" off ?_
    intro j
    have h : r≠"candidate_vto_copy_26" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (238 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_7" off ?_
    intro j
    have h : r≠"candidate_vbmm_7" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (237 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_6" off ?_
    intro j
    have h : r≠"candidate_vbmm_6" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (236 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vmm_4" off ?_
    intro j
    have h : r≠"candidate_vmm_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (235 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_25" off ?_
    intro j
    have h : r≠"candidate_vto_copy_25" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (234 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax_1" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (233 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_3" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (232 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vgt_1" off ?_
    intro j
    have h : r≠"candidate_vgt_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (231 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vsub_3" off ?_
    intro j
    have h : r≠"candidate_vsub_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (230 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vadd_7" off ?_
    intro j
    have h : r≠"candidate_vadd_7" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (229 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_20" off ?_
    intro j
    have h : r≠"candidate_vmul_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (228 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_4" off ?_
    intro j
    have h : r≠"candidate_vbmm_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (227 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_24" off ?_
    intro j
    have h : r≠"candidate_vto_copy_24" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (226 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_23" off ?_
    intro j
    have h : r≠"candidate_vto_copy_23" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (225 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_22" off ?_
    intro j
    have h : r≠"candidate_vto_copy_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (224 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax" off ?_
    intro j
    have h : r≠"candidate_vsoftmax" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (223 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_2" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (222 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vgt" off ?_
    intro j
    have h : r≠"candidate_vgt" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (221 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vsub_2" off ?_
    intro j
    have h : r≠"candidate_vsub_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (220 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vadd_6" off ?_
    intro j
    have h : r≠"candidate_vadd_6" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (219 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_19" off ?_
    intro j
    have h : r≠"candidate_vmul_19" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (218 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_2" off ?_
    intro j
    have h : r≠"candidate_vbmm_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (217 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_21" off ?_
    intro j
    have h : r≠"candidate_vto_copy_21" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (216 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_20" off ?_
    intro j
    have h : r≠"candidate_vto_copy_20" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (215 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vcat_3" off ?_
    intro j
    have h : r≠"candidate_vcat_3" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (214 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vcat_2" off ?_
    intro j
    have h : r≠"candidate_vcat_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (213 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vbmm_1" off ?_
    intro j
    have h : r≠"candidate_vbmm_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (212 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vbmm" off ?_
    intro j
    have h : r≠"candidate_vbmm" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (211 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vcat_1" off ?_
    intro j
    have h : r≠"candidate_vcat_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (210 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd_5" off ?_
    intro j
    have h : r≠"candidate_vadd_5" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (209 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_18" off ?_
    intro j
    have h : r≠"candidate_vmul_18" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (208 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_17" off ?_
    intro j
    have h : r≠"candidate_vmul_17" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (207 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vsub_1" off ?_
    intro j
    have h : r≠"candidate_vsub_1" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (206 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_16" off ?_
    intro j
    have h : r≠"candidate_vmul_16" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (205 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_15" off ?_
    intro j
    have h : r≠"candidate_vmul_15" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (204 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vcat" off ?_
    intro j
    have h : r≠"candidate_vcat" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (203 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_4" off ?_
    intro j
    have h : r≠"candidate_vadd_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (202 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_14" off ?_
    intro j
    have h : r≠"candidate_vmul_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (201 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_13" off ?_
    intro j
    have h : r≠"candidate_vmul_13" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (200 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsub" off ?_
    intro j
    have h : r≠"candidate_vsub" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (199 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_12" off ?_
    intro j
    have h : r≠"candidate_vmul_12" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (198 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_11" off ?_
    intro j
    have h : r≠"candidate_vmul_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (197 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_19" off ?_
    intro j
    have h : r≠"candidate_vto_copy_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (196 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_10" off ?_
    intro j
    have h : r≠"candidate_vmul_10" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (195 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_9" off ?_
    intro j
    have h : r≠"candidate_vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (194 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vrsqrt_1" off ?_
    intro j
    have h : r≠"candidate_vrsqrt_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (193 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_3" off ?_
    intro j
    have h : r≠"candidate_vadd_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (192 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmean_1" off ?_
    intro j
    have h : r≠"candidate_vmean_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (191 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_2" off ?_
    intro j
    have h : r≠"candidate_vpow_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (190 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_18" off ?_
    intro j
    have h : r≠"candidate_vto_copy_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (189 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "candidate_vmm_2" off ?_
    intro j
    have h : r≠"candidate_vmm_2" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (188 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vmm_1" off ?_
    intro j
    have h : r≠"candidate_vmm_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (187 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_17" off ?_
    intro j
    have h : r≠"candidate_vto_copy_17" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (186 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_8" off ?_
    intro j
    have h : r≠"candidate_vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (185 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_7" off ?_
    intro j
    have h : r≠"candidate_vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (184 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vrsqrt" off ?_
    intro j
    have h : r≠"candidate_vrsqrt" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (183 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_2" off ?_
    intro j
    have h : r≠"candidate_vadd_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (182 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmean" off ?_
    intro j
    have h : r≠"candidate_vmean" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (181 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_1" off ?_
    intro j
    have h : r≠"candidate_vpow_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (180 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_16" off ?_
    intro j
    have h : r≠"candidate_vto_copy_16" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (179 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmm" off ?_
    intro j
    have h : r≠"candidate_vmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (178 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vto_copy_6" off ?_
    intro j
    have h : r≠"candidate_vto_copy_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (177 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vto_copy_5" off ?_
    intro j
    have h : r≠"candidate_vto_copy_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (176 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vto_copy_4" off ?_
    intro j
    have h : r≠"candidate_vto_copy_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (175 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "candidate_vto_copy_3" off ?_
    intro j
    have h : r≠"candidate_vto_copy_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (174 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vto_copy_2" off ?_
    intro j
    have h : r≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (173 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vto_copy_1" off ?_
    intro j
    have h : r≠"candidate_vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (172 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy" off ?_
    intro j
    have h : r≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (171 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_6" off ?_
    intro j
    have h : r≠"candidate_vmul_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (170 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_5" off ?_
    intro j
    have h : r≠"candidate_vmul_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (169 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_1" off ?_
    intro j
    have h : r≠"candidate_vadd_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (168 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_4" off ?_
    intro j
    have h : r≠"candidate_vmul_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (167 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "candidate_vmul_3" off ?_
    intro j
    have h : r≠"candidate_vmul_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (166 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vmul_2" off ?_
    intro j
    have h : r≠"candidate_vmul_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (165 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd" off ?_
    intro j
    have h : r≠"candidate_vadd" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (164 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_1" off ?_
    intro j
    have h : r≠"candidate_vmul_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (163 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul" off ?_
    intro j
    have h : r≠"candidate_vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (162 : Fin 324) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
