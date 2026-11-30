import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.IO
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_fwd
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
      valid.2.1 (0 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "parameter1" :=
      valid.2.1 (1 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "parameter2" :=
      valid.2.1 (2 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "parameter3" :=
      valid.2.1 (3 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "parameter4" :=
      valid.2.1 (4 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "parameter5" :=
      valid.2.1 (5 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "parameter6" :=
      valid.2.1 (6 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "input0" :=
      valid.2.1 (7 : Fin 8) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (0 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_1" :=
      valid.2.2.2 (1 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd" :=
      valid.2.2.2 (2 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vmul_2" :=
      valid.2.2.2 (3 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "vmul_3" :=
      valid.2.2.2 (4 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmul_4" :=
      valid.2.2.2 (5 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_1" :=
      valid.2.2.2 (6 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_5" :=
      valid.2.2.2 (7 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_6" :=
      valid.2.2.2 (8 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (9 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vto_copy_1" :=
      valid.2.2.2 (10 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (11 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "vto_copy_3" :=
      valid.2.2.2 (12 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vto_copy_4" :=
      valid.2.2.2 (13 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_5" :=
      valid.2.2.2 (14 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_6" :=
      valid.2.2.2 (15 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmm" :=
      valid.2.2.2 (16 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_16" :=
      valid.2.2.2 (17 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_1" :=
      valid.2.2.2 (18 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmean" :=
      valid.2.2.2 (19 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_2" :=
      valid.2.2.2 (20 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vrsqrt" :=
      valid.2.2.2 (21 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_7" :=
      valid.2.2.2 (22 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_8" :=
      valid.2.2.2 (23 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_17" :=
      valid.2.2.2 (24 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vmm_1" :=
      valid.2.2.2 (25 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "vmm_2" :=
      valid.2.2.2 (26 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_18" :=
      valid.2.2.2 (27 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vpow_2" :=
      valid.2.2.2 (28 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vmean_1" :=
      valid.2.2.2 (29 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vadd_3" :=
      valid.2.2.2 (30 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "vrsqrt_1" :=
      valid.2.2.2 (31 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_9" :=
      valid.2.2.2 (32 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_10" :=
      valid.2.2.2 (33 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_19" :=
      valid.2.2.2 (34 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_11" :=
      valid.2.2.2 (35 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_12" :=
      valid.2.2.2 (36 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsub" :=
      valid.2.2.2 (37 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_13" :=
      valid.2.2.2 (38 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_14" :=
      valid.2.2.2 (39 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_4" :=
      valid.2.2.2 (40 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vcat" :=
      valid.2.2.2 (41 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_15" :=
      valid.2.2.2 (42 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_16" :=
      valid.2.2.2 (43 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vsub_1" :=
      valid.2.2.2 (44 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_17" :=
      valid.2.2.2 (45 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmul_18" :=
      valid.2.2.2 (46 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd_5" :=
      valid.2.2.2 (47 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vcat_1" :=
      valid.2.2.2 (48 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vbmm" :=
      valid.2.2.2 (49 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vbmm_1" :=
      valid.2.2.2 (50 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vcat_2" :=
      valid.2.2.2 (51 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "vcat_3" :=
      valid.2.2.2 (52 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_20" :=
      valid.2.2.2 (53 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_21" :=
      valid.2.2.2 (54 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_2" :=
      valid.2.2.2 (55 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_19" :=
      valid.2.2.2 (56 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vadd_6" :=
      valid.2.2.2 (57 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vsub_2" :=
      valid.2.2.2 (58 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vgt" :=
      valid.2.2.2 (59 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_2" :=
      valid.2.2.2 (60 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax" :=
      valid.2.2.2 (61 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_22" :=
      valid.2.2.2 (62 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_3" :=
      valid.2.2.2 (63 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_23" :=
      valid.2.2.2 (64 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "vto_copy_24" :=
      valid.2.2.2 (65 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_4" :=
      valid.2.2.2 (66 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmul_20" :=
      valid.2.2.2 (67 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vadd_7" :=
      valid.2.2.2 (68 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vsub_3" :=
      valid.2.2.2 (69 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vgt_1" :=
      valid.2.2.2 (70 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmasked_fill_3" :=
      valid.2.2.2 (71 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vsoftmax_1" :=
      valid.2.2.2 (72 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vto_copy_25" :=
      valid.2.2.2 (73 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vbmm_5" :=
      valid.2.2.2 (74 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vcat_4" :=
      valid.2.2.2 (75 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "vmm_3" :=
      valid.2.2.2 (76 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (77 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (78 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd" :=
      valid.2.2.2 (79 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vmul_2" :=
      valid.2.2.2 (80 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "candidate_vmul_3" :=
      valid.2.2.2 (81 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmul_4" :=
      valid.2.2.2 (82 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_1" :=
      valid.2.2.2 (83 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_5" :=
      valid.2.2.2 (84 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_6" :=
      valid.2.2.2 (85 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (86 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vto_copy_1" :=
      valid.2.2.2 (87 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (88 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=163840)
    intro i
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      valid.2.2.2 (89 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vto_copy_4" :=
      valid.2.2.2 (90 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_5" :=
      valid.2.2.2 (91 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=524288)
    intro i
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_6" :=
      valid.2.2.2 (92 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmm" :=
      valid.2.2.2 (93 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_16" :=
      valid.2.2.2 (94 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_1" :=
      valid.2.2.2 (95 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmean" :=
      valid.2.2.2 (96 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_2" :=
      valid.2.2.2 (97 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vrsqrt" :=
      valid.2.2.2 (98 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_7" :=
      valid.2.2.2 (99 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_8" :=
      valid.2.2.2 (100 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_17" :=
      valid.2.2.2 (101 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vmm_1" :=
      valid.2.2.2 (102 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=81920)
    intro i
    have h : TileShape.linearIndex [81920] (i,PUnit.unit) < bounds "candidate_vmm_2" :=
      valid.2.2.2 (103 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_18" :=
      valid.2.2.2 (104 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vpow_2" :=
      valid.2.2.2 (105 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vmean_1" :=
      valid.2.2.2 (106 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vadd_3" :=
      valid.2.2.2 (107 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=256)
    intro i
    have h : TileShape.linearIndex [256] (i,PUnit.unit) < bounds "candidate_vrsqrt_1" :=
      valid.2.2.2 (108 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_9" :=
      valid.2.2.2 (109 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_10" :=
      valid.2.2.2 (110 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_19" :=
      valid.2.2.2 (111 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_11" :=
      valid.2.2.2 (112 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_12" :=
      valid.2.2.2 (113 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsub" :=
      valid.2.2.2 (114 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_13" :=
      valid.2.2.2 (115 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_14" :=
      valid.2.2.2 (116 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_4" :=
      valid.2.2.2 (117 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vcat" :=
      valid.2.2.2 (118 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_15" :=
      valid.2.2.2 (119 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_16" :=
      valid.2.2.2 (120 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vsub_1" :=
      valid.2.2.2 (121 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_17" :=
      valid.2.2.2 (122 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmul_18" :=
      valid.2.2.2 (123 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd_5" :=
      valid.2.2.2 (124 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vcat_1" :=
      valid.2.2.2 (125 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vbmm" :=
      valid.2.2.2 (126 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vbmm_1" :=
      valid.2.2.2 (127 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vcat_2" :=
      valid.2.2.2 (128 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=393216)
    intro i
    have h : TileShape.linearIndex [393216] (i,PUnit.unit) < bounds "candidate_vcat_3" :=
      valid.2.2.2 (129 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_20" :=
      valid.2.2.2 (130 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_21" :=
      valid.2.2.2 (131 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_2" :=
      valid.2.2.2 (132 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_19" :=
      valid.2.2.2 (133 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vadd_6" :=
      valid.2.2.2 (134 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vsub_2" :=
      valid.2.2.2 (135 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vgt" :=
      valid.2.2.2 (136 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_2" :=
      valid.2.2.2 (137 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax" :=
      valid.2.2.2 (138 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_22" :=
      valid.2.2.2 (139 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_3" :=
      valid.2.2.2 (140 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_23" :=
      valid.2.2.2 (141 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=196608)
    intro i
    have h : TileShape.linearIndex [196608] (i,PUnit.unit) < bounds "candidate_vto_copy_24" :=
      valid.2.2.2 (142 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_4" :=
      valid.2.2.2 (143 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmul_20" :=
      valid.2.2.2 (144 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vadd_7" :=
      valid.2.2.2 (145 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vsub_3" :=
      valid.2.2.2 (146 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vgt_1" :=
      valid.2.2.2 (147 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmasked_fill_3" :=
      valid.2.2.2 (148 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vsoftmax_1" :=
      valid.2.2.2 (149 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vto_copy_25" :=
      valid.2.2.2 (150 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vbmm_5" :=
      valid.2.2.2 (151 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=262144)
    intro i
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vcat_4" :=
      valid.2.2.2 (152 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=131072)
    intro i
    have h : TileShape.linearIndex [131072] (i,PUnit.unit) < bounds "candidate_vmm_3" :=
      valid.2.2.2 (153 : Fin 154) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes78, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, writes42, writes43, writes44, writes45, writes46, writes47, writes48, writes49, writes50, writes51, writes52, writes53, writes54, writes55, writes56, writes57, writes58, writes59, writes60, writes61, writes62, writes63, writes64, writes65, writes66, writes67, writes68, writes69, writes70, writes71, writes72, writes73, writes74, writes75, writes76, writes77, writes78, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40, written41, written42, written43, written44, written45, written46, written47, written48, written49, written50, written51, written52, written53, written54, written55, written56, written57, written58, written59, written60, written61, written62, written63, written64, written65, written66, written67, written68, written69, written70, written71, written72, written73, written74, written75, written76, written77,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=131072) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmm_3" off ?_
    intro j
    have h : r≠"vmm_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (76 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vcat_4" off ?_
    intro j
    have h : r≠"vcat_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (75 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_5" off ?_
    intro j
    have h : r≠"vbmm_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (74 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_25" off ?_
    intro j
    have h : r≠"vto_copy_25" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (73 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax_1" off ?_
    intro j
    have h : r≠"vsoftmax_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (72 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_3" off ?_
    intro j
    have h : r≠"vmasked_fill_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (71 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vgt_1" off ?_
    intro j
    have h : r≠"vgt_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (70 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vsub_3" off ?_
    intro j
    have h : r≠"vsub_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (69 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vadd_7" off ?_
    intro j
    have h : r≠"vadd_7" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (68 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_20" off ?_
    intro j
    have h : r≠"vmul_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (67 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_4" off ?_
    intro j
    have h : r≠"vbmm_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (66 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_24" off ?_
    intro j
    have h : r≠"vto_copy_24" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (65 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_23" off ?_
    intro j
    have h : r≠"vto_copy_23" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (64 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_3" off ?_
    intro j
    have h : r≠"vbmm_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (63 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy_22" off ?_
    intro j
    have h : r≠"vto_copy_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (62 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vsoftmax" off ?_
    intro j
    have h : r≠"vsoftmax" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (61 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmasked_fill_2" off ?_
    intro j
    have h : r≠"vmasked_fill_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (60 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vgt" off ?_
    intro j
    have h : r≠"vgt" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (59 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vsub_2" off ?_
    intro j
    have h : r≠"vsub_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (58 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vadd_6" off ?_
    intro j
    have h : r≠"vadd_6" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (57 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul_19" off ?_
    intro j
    have h : r≠"vmul_19" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (56 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vbmm_2" off ?_
    intro j
    have h : r≠"vbmm_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (55 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_21" off ?_
    intro j
    have h : r≠"vto_copy_21" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (54 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "vto_copy_20" off ?_
    intro j
    have h : r≠"vto_copy_20" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (53 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vcat_3" off ?_
    intro j
    have h : r≠"vcat_3" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (52 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vcat_2" off ?_
    intro j
    have h : r≠"vcat_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (51 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vbmm_1" off ?_
    intro j
    have h : r≠"vbmm_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (50 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "vbmm" off ?_
    intro j
    have h : r≠"vbmm" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (49 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vcat_1" off ?_
    intro j
    have h : r≠"vcat_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (48 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd_5" off ?_
    intro j
    have h : r≠"vadd_5" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (47 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_18" off ?_
    intro j
    have h : r≠"vmul_18" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (46 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_17" off ?_
    intro j
    have h : r≠"vmul_17" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (45 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vsub_1" off ?_
    intro j
    have h : r≠"vsub_1" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (44 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_16" off ?_
    intro j
    have h : r≠"vmul_16" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (43 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmul_15" off ?_
    intro j
    have h : r≠"vmul_15" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (42 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vcat" off ?_
    intro j
    have h : r≠"vcat" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (41 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_4" off ?_
    intro j
    have h : r≠"vadd_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (40 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_14" off ?_
    intro j
    have h : r≠"vmul_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (39 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_13" off ?_
    intro j
    have h : r≠"vmul_13" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (38 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsub" off ?_
    intro j
    have h : r≠"vsub" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (37 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_12" off ?_
    intro j
    have h : r≠"vmul_12" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (36 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_11" off ?_
    intro j
    have h : r≠"vmul_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (35 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_19" off ?_
    intro j
    have h : r≠"vto_copy_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (34 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_10" off ?_
    intro j
    have h : r≠"vmul_10" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (33 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_9" off ?_
    intro j
    have h : r≠"vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (32 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vrsqrt_1" off ?_
    intro j
    have h : r≠"vrsqrt_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (31 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_3" off ?_
    intro j
    have h : r≠"vadd_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (30 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmean_1" off ?_
    intro j
    have h : r≠"vmean_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (29 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_2" off ?_
    intro j
    have h : r≠"vpow_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (28 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_18" off ?_
    intro j
    have h : r≠"vto_copy_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (27 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "vmm_2" off ?_
    intro j
    have h : r≠"vmm_2" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (26 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vmm_1" off ?_
    intro j
    have h : r≠"vmm_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (25 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_17" off ?_
    intro j
    have h : r≠"vto_copy_17" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (24 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_8" off ?_
    intro j
    have h : r≠"vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (23 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_7" off ?_
    intro j
    have h : r≠"vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (22 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vrsqrt" off ?_
    intro j
    have h : r≠"vrsqrt" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (21 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_2" off ?_
    intro j
    have h : r≠"vadd_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (20 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmean" off ?_
    intro j
    have h : r≠"vmean" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (19 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vpow_1" off ?_
    intro j
    have h : r≠"vpow_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_16" off ?_
    intro j
    have h : r≠"vto_copy_16" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (17 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmm" off ?_
    intro j
    have h : r≠"vmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (16 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vto_copy_6" off ?_
    intro j
    have h : r≠"vto_copy_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (15 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vto_copy_5" off ?_
    intro j
    have h : r≠"vto_copy_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (14 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vto_copy_4" off ?_
    intro j
    have h : r≠"vto_copy_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (13 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "vto_copy_3" off ?_
    intro j
    have h : r≠"vto_copy_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (12 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vto_copy_2" off ?_
    intro j
    have h : r≠"vto_copy_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (11 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vto_copy_1" off ?_
    intro j
    have h : r≠"vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (10 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vto_copy" off ?_
    intro j
    have h : r≠"vto_copy" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (9 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vmul_6" off ?_
    intro j
    have h : r≠"vmul_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (8 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "vmul_5" off ?_
    intro j
    have h : r≠"vmul_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (7 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd_1" off ?_
    intro j
    have h : r≠"vadd_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (6 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_4" off ?_
    intro j
    have h : r≠"vmul_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (5 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "vmul_3" off ?_
    intro j
    have h : r≠"vmul_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (4 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "vmul_2" off ?_
    intro j
    have h : r≠"vmul_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (3 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vadd" off ?_
    intro j
    have h : r≠"vadd" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (2 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "vmul_1" off ?_
    intro j
    have h : r≠"vmul_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (1 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "vmul" off ?_
    intro j
    have h : r≠"vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (0 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes78, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, writes26, writes27, writes28, writes29, writes30, writes31, writes32, writes33, writes34, writes35, writes36, writes37, writes38, writes39, writes40, writes41, writes42, writes43, writes44, writes45, writes46, writes47, writes48, writes49, writes50, writes51, writes52, writes53, writes54, writes55, writes56, writes57, writes58, writes59, writes60, writes61, writes62, writes63, writes64, writes65, writes66, writes67, writes68, writes69, writes70, writes71, writes72, writes73, writes74, writes75, writes76, writes77, writes78, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24, written25, written26, written27, written28, written29, written30, written31, written32, written33, written34, written35, written36, written37, written38, written39, written40, written41, written42, written43, written44, written45, written46, written47, written48, written49, written50, written51, written52, written53, written54, written55, written56, written57, written58, written59, written60, written61, written62, written63, written64, written65, written66, written67, written68, written69, written70, written71, written72, written73, written74, written75, written76, written77,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=131072) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmm_3" off ?_
    intro j
    have h : r≠"candidate_vmm_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (153 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vcat_4" off ?_
    intro j
    have h : r≠"candidate_vcat_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (152 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_5" off ?_
    intro j
    have h : r≠"candidate_vbmm_5" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (151 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_25" off ?_
    intro j
    have h : r≠"candidate_vto_copy_25" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (150 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax_1" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_1" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (149 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_3" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (148 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vgt_1" off ?_
    intro j
    have h : r≠"candidate_vgt_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (147 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vsub_3" off ?_
    intro j
    have h : r≠"candidate_vsub_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (146 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vadd_7" off ?_
    intro j
    have h : r≠"candidate_vadd_7" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (145 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_20" off ?_
    intro j
    have h : r≠"candidate_vmul_20" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (144 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_4" off ?_
    intro j
    have h : r≠"candidate_vbmm_4" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (143 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_24" off ?_
    intro j
    have h : r≠"candidate_vto_copy_24" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (142 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_23" off ?_
    intro j
    have h : r≠"candidate_vto_copy_23" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (141 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_3" off ?_
    intro j
    have h : r≠"candidate_vbmm_3" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (140 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy_22" off ?_
    intro j
    have h : r≠"candidate_vto_copy_22" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (139 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vsoftmax" off ?_
    intro j
    have h : r≠"candidate_vsoftmax" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (138 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmasked_fill_2" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (137 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vgt" off ?_
    intro j
    have h : r≠"candidate_vgt" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (136 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vsub_2" off ?_
    intro j
    have h : r≠"candidate_vsub_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (135 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vadd_6" off ?_
    intro j
    have h : r≠"candidate_vadd_6" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (134 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul_19" off ?_
    intro j
    have h : r≠"candidate_vmul_19" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (133 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vbmm_2" off ?_
    intro j
    have h : r≠"candidate_vbmm_2" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (132 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_21" off ?_
    intro j
    have h : r≠"candidate_vto_copy_21" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (131 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=196608) r "candidate_vto_copy_20" off ?_
    intro j
    have h : r≠"candidate_vto_copy_20" ∨ off≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (130 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vcat_3" off ?_
    intro j
    have h : r≠"candidate_vcat_3" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (129 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vcat_2" off ?_
    intro j
    have h : r≠"candidate_vcat_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (128 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vbmm_1" off ?_
    intro j
    have h : r≠"candidate_vbmm_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (127 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=262144) r "candidate_vbmm" off ?_
    intro j
    have h : r≠"candidate_vbmm" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (126 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vcat_1" off ?_
    intro j
    have h : r≠"candidate_vcat_1" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (125 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd_5" off ?_
    intro j
    have h : r≠"candidate_vadd_5" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (124 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_18" off ?_
    intro j
    have h : r≠"candidate_vmul_18" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (123 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_17" off ?_
    intro j
    have h : r≠"candidate_vmul_17" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (122 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vsub_1" off ?_
    intro j
    have h : r≠"candidate_vsub_1" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (121 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_16" off ?_
    intro j
    have h : r≠"candidate_vmul_16" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (120 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmul_15" off ?_
    intro j
    have h : r≠"candidate_vmul_15" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (119 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vcat" off ?_
    intro j
    have h : r≠"candidate_vcat" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (118 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_4" off ?_
    intro j
    have h : r≠"candidate_vadd_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (117 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_14" off ?_
    intro j
    have h : r≠"candidate_vmul_14" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (116 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_13" off ?_
    intro j
    have h : r≠"candidate_vmul_13" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (115 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsub" off ?_
    intro j
    have h : r≠"candidate_vsub" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (114 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_12" off ?_
    intro j
    have h : r≠"candidate_vmul_12" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (113 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_11" off ?_
    intro j
    have h : r≠"candidate_vmul_11" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (112 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_19" off ?_
    intro j
    have h : r≠"candidate_vto_copy_19" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (111 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_10" off ?_
    intro j
    have h : r≠"candidate_vmul_10" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (110 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_9" off ?_
    intro j
    have h : r≠"candidate_vmul_9" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (109 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vrsqrt_1" off ?_
    intro j
    have h : r≠"candidate_vrsqrt_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (108 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_3" off ?_
    intro j
    have h : r≠"candidate_vadd_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (107 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmean_1" off ?_
    intro j
    have h : r≠"candidate_vmean_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (106 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_2" off ?_
    intro j
    have h : r≠"candidate_vpow_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (105 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_18" off ?_
    intro j
    have h : r≠"candidate_vto_copy_18" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (104 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=81920) r "candidate_vmm_2" off ?_
    intro j
    have h : r≠"candidate_vmm_2" ∨ off≠TileShape.linearIndex [81920] (j,PUnit.unit) :=
      outside.2 (103 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vmm_1" off ?_
    intro j
    have h : r≠"candidate_vmm_1" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (102 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_17" off ?_
    intro j
    have h : r≠"candidate_vto_copy_17" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (101 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_8" off ?_
    intro j
    have h : r≠"candidate_vmul_8" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (100 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_7" off ?_
    intro j
    have h : r≠"candidate_vmul_7" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (99 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vrsqrt" off ?_
    intro j
    have h : r≠"candidate_vrsqrt" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (98 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_2" off ?_
    intro j
    have h : r≠"candidate_vadd_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (97 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmean" off ?_
    intro j
    have h : r≠"candidate_vmean" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (96 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vpow_1" off ?_
    intro j
    have h : r≠"candidate_vpow_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (95 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_16" off ?_
    intro j
    have h : r≠"candidate_vto_copy_16" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (94 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmm" off ?_
    intro j
    have h : r≠"candidate_vmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (93 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vto_copy_6" off ?_
    intro j
    have h : r≠"candidate_vto_copy_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (92 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vto_copy_5" off ?_
    intro j
    have h : r≠"candidate_vto_copy_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (91 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vto_copy_4" off ?_
    intro j
    have h : r≠"candidate_vto_copy_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (90 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "candidate_vto_copy_3" off ?_
    intro j
    have h : r≠"candidate_vto_copy_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (89 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vto_copy_2" off ?_
    intro j
    have h : r≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (88 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vto_copy_1" off ?_
    intro j
    have h : r≠"candidate_vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (87 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vto_copy" off ?_
    intro j
    have h : r≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (86 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_6" off ?_
    intro j
    have h : r≠"candidate_vmul_6" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (85 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=524288) r "candidate_vmul_5" off ?_
    intro j
    have h : r≠"candidate_vmul_5" ∨ off≠TileShape.linearIndex [524288] (j,PUnit.unit) :=
      outside.2 (84 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd_1" off ?_
    intro j
    have h : r≠"candidate_vadd_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (83 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_4" off ?_
    intro j
    have h : r≠"candidate_vmul_4" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (82 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=163840) r "candidate_vmul_3" off ?_
    intro j
    have h : r≠"candidate_vmul_3" ∨ off≠TileShape.linearIndex [163840] (j,PUnit.unit) :=
      outside.2 (81 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=393216) r "candidate_vmul_2" off ?_
    intro j
    have h : r≠"candidate_vmul_2" ∨ off≠TileShape.linearIndex [393216] (j,PUnit.unit) :=
      outside.2 (80 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vadd" off ?_
    intro j
    have h : r≠"candidate_vadd" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (79 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=256) r "candidate_vmul_1" off ?_
    intro j
    have h : r≠"candidate_vmul_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (78 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=131072) r "candidate_vmul" off ?_
    intro j
    have h : r≠"candidate_vmul" ∨ off≠TileShape.linearIndex [131072] (j,PUnit.unit) :=
      outside.2 (77 : Fin 154) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
