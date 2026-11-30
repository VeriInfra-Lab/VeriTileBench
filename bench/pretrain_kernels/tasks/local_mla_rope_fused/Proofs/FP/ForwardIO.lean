import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.PrefixFrame
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)
open VeriTile.Bench.PretrainKernels.local_mla_rope_fused
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName→Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : Caps bounds := by
  intro r n member
  simp only [regions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩
  · refine bound_of_lanes (n:=73728) ?_
    intro j
    have lane : TileShape.linearIndex [73728] (j,PUnit.unit)<bounds "input0" :=
      valid.2.1 (0 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=98304) ?_
    intro j
    have lane : TileShape.linearIndex [98304] (j,PUnit.unit)<bounds "input1" :=
      valid.2.1 (1 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=2048) ?_
    intro j
    have lane : TileShape.linearIndex [2048] (j,PUnit.unit)<bounds "input2" :=
      valid.2.1 (2 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "vto_copy" :=
      valid.2.2.2 (0 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "vdiv" :=
      valid.2.2.2 (1 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "vpow_1" :=
      valid.2.2.2 (2 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "vreciprocal" :=
      valid.2.2.2 (3 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "vmul" :=
      valid.2.2.2 (4 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=128) ?_
    intro j
    have lane : TileShape.linearIndex [128] (j,PUnit.unit)<bounds "vto_copy_4" :=
      valid.2.2.2 (5 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=512) ?_
    intro j
    have lane : TileShape.linearIndex [512] (j,PUnit.unit)<bounds "vbmm" :=
      valid.2.2.2 (6 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vcat_2" :=
      valid.2.2.2 (7 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vcos_1" :=
      valid.2.2.2 (8 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_5" :=
      valid.2.2.2 (9 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vsin_1" :=
      valid.2.2.2 (10 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_6" :=
      valid.2.2.2 (11 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vto_copy_5" :=
      valid.2.2.2 (12 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vto_copy_6" :=
      valid.2.2.2 (13 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vmul_7" :=
      valid.2.2.2 (14 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vmul_8" :=
      valid.2.2.2 (15 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vsub" :=
      valid.2.2.2 (16 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vmul_9" :=
      valid.2.2.2 (17 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vmul_10" :=
      valid.2.2.2 (18 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "vadd" :=
      valid.2.2.2 (19 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=24576) ?_
    intro j
    have lane : TileShape.linearIndex [24576] (j,PUnit.unit)<bounds "vcat_3" :=
      valid.2.2.2 (20 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_11" :=
      valid.2.2.2 (21 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_12" :=
      valid.2.2.2 (22 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vsub_1" :=
      valid.2.2.2 (23 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_13" :=
      valid.2.2.2 (24 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vmul_14" :=
      valid.2.2.2 (25 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "vadd_1" :=
      valid.2.2.2 (26 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=2048) ?_
    intro j
    have lane : TileShape.linearIndex [2048] (j,PUnit.unit)<bounds "vcat_4" :=
      valid.2.2.2 (27 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=73728) ?_
    intro j
    have lane : TileShape.linearIndex [73728] (j,PUnit.unit)<bounds "vcat_5" :=
      valid.2.2.2 (28 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=73728) ?_
    intro j
    have lane : TileShape.linearIndex [73728] (j,PUnit.unit)<bounds "vcat_6" :=
      valid.2.2.2 (29 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=196608) ?_
    intro j
    have lane : TileShape.linearIndex [196608] (j,PUnit.unit)<bounds "vcat_7" :=
      valid.2.2.2 (30 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=196608) ?_
    intro j
    have lane : TileShape.linearIndex [196608] (j,PUnit.unit)<bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "candidate_vto_copy" :=
      valid.2.2.2 (31 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "candidate_vdiv" :=
      valid.2.2.2 (32 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "candidate_vpow_1" :=
      valid.2.2.2 (33 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "candidate_vreciprocal" :=
      valid.2.2.2 (34 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=4) ?_
    intro j
    have lane : TileShape.linearIndex [4] (j,PUnit.unit)<bounds "candidate_vmul" :=
      valid.2.2.2 (35 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=512) ?_
    intro j
    have lane : TileShape.linearIndex [512] (j,PUnit.unit)<bounds "candidate_vmul_1" :=
      valid.2.2.2 (36 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vcat" :=
      valid.2.2.2 (37 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vcos" :=
      valid.2.2.2 (38 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_2" :=
      valid.2.2.2 (39 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vto_copy_1" :=
      valid.2.2.2 (40 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vcat_1" :=
      valid.2.2.2 (41 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vsin" :=
      valid.2.2.2 (42 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_3" :=
      valid.2.2.2 (43 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (44 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vmul_5" :=
      valid.2.2.2 (45 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vmul_6" :=
      valid.2.2.2 (46 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vsub" :=
      valid.2.2.2 (47 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vmul_7" :=
      valid.2.2.2 (48 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vmul_8" :=
      valid.2.2.2 (49 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=12288) ?_
    intro j
    have lane : TileShape.linearIndex [12288] (j,PUnit.unit)<bounds "candidate_vadd" :=
      valid.2.2.2 (50 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=24576) ?_
    intro j
    have lane : TileShape.linearIndex [24576] (j,PUnit.unit)<bounds "candidate_vcat_2" :=
      valid.2.2.2 (51 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=73728) ?_
    intro j
    have lane : TileShape.linearIndex [73728] (j,PUnit.unit)<bounds "candidate_vcat_3" :=
      valid.2.2.2 (52 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_9" :=
      valid.2.2.2 (53 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_10" :=
      valid.2.2.2 (54 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vsub_1" :=
      valid.2.2.2 (55 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_11" :=
      valid.2.2.2 (56 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vmul_12" :=
      valid.2.2.2 (57 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=1024) ?_
    intro j
    have lane : TileShape.linearIndex [1024] (j,PUnit.unit)<bounds "candidate_vadd_1" :=
      valid.2.2.2 (58 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=2048) ?_
    intro j
    have lane : TileShape.linearIndex [2048] (j,PUnit.unit)<bounds "candidate_vcat_4" :=
      valid.2.2.2 (59 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=73728) ?_
    intro j
    have lane : TileShape.linearIndex [73728] (j,PUnit.unit)<bounds "candidate_vcat_5" :=
      valid.2.2.2 (60 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine bound_of_lanes (n:=196608) ?_
    intro j
    have lane : TileShape.linearIndex [196608] (j,PUnit.unit)<bounds "candidate_vcat_6" :=
      valid.2.2.2 (61 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

theorem outside_io {vals : interface.Inputs} {r : RegionName} {i : Nat}
    (outside : interface.Outside vals r i) : FrameOutside (regions.drop 3) r i := by
  intro p member
  simp only [regions,List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine outside_of_lanes (n:=4) r "vto_copy" i ?_
    intro j
    have lane : r≠"vto_copy" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (0 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "vdiv" i ?_
    intro j
    have lane : r≠"vdiv" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (1 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "vpow_1" i ?_
    intro j
    have lane : r≠"vpow_1" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (2 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "vreciprocal" i ?_
    intro j
    have lane : r≠"vreciprocal" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (3 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "vmul" i ?_
    intro j
    have lane : r≠"vmul" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (4 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=128) r "vto_copy_4" i ?_
    intro j
    have lane : r≠"vto_copy_4" ∨ i≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (5 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=512) r "vbmm" i ?_
    intro j
    have lane : r≠"vbmm" ∨ i≠TileShape.linearIndex [512] (j,PUnit.unit) :=
      outside.2 (6 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vcat_2" i ?_
    intro j
    have lane : r≠"vcat_2" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (7 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vcos_1" i ?_
    intro j
    have lane : r≠"vcos_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (8 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_5" i ?_
    intro j
    have lane : r≠"vmul_5" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (9 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vsin_1" i ?_
    intro j
    have lane : r≠"vsin_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (10 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_6" i ?_
    intro j
    have lane : r≠"vmul_6" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (11 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vto_copy_5" i ?_
    intro j
    have lane : r≠"vto_copy_5" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (12 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vto_copy_6" i ?_
    intro j
    have lane : r≠"vto_copy_6" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (13 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vmul_7" i ?_
    intro j
    have lane : r≠"vmul_7" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (14 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vmul_8" i ?_
    intro j
    have lane : r≠"vmul_8" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (15 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vsub" i ?_
    intro j
    have lane : r≠"vsub" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (16 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vmul_9" i ?_
    intro j
    have lane : r≠"vmul_9" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (17 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vmul_10" i ?_
    intro j
    have lane : r≠"vmul_10" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (18 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "vadd" i ?_
    intro j
    have lane : r≠"vadd" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (19 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=24576) r "vcat_3" i ?_
    intro j
    have lane : r≠"vcat_3" ∨ i≠TileShape.linearIndex [24576] (j,PUnit.unit) :=
      outside.2 (20 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_11" i ?_
    intro j
    have lane : r≠"vmul_11" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (21 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_12" i ?_
    intro j
    have lane : r≠"vmul_12" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (22 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vsub_1" i ?_
    intro j
    have lane : r≠"vsub_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (23 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_13" i ?_
    intro j
    have lane : r≠"vmul_13" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (24 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vmul_14" i ?_
    intro j
    have lane : r≠"vmul_14" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (25 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "vadd_1" i ?_
    intro j
    have lane : r≠"vadd_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (26 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=2048) r "vcat_4" i ?_
    intro j
    have lane : r≠"vcat_4" ∨ i≠TileShape.linearIndex [2048] (j,PUnit.unit) :=
      outside.2 (27 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=73728) r "vcat_5" i ?_
    intro j
    have lane : r≠"vcat_5" ∨ i≠TileShape.linearIndex [73728] (j,PUnit.unit) :=
      outside.2 (28 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=73728) r "vcat_6" i ?_
    intro j
    have lane : r≠"vcat_6" ∨ i≠TileShape.linearIndex [73728] (j,PUnit.unit) :=
      outside.2 (29 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=196608) r "vcat_7" i ?_
    intro j
    have lane : r≠"vcat_7" ∨ i≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (30 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=196608) r "out" i ?_
    intro j
    have lane : r≠"out" ∨ i≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "candidate_vto_copy" i ?_
    intro j
    have lane : r≠"candidate_vto_copy" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (31 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "candidate_vdiv" i ?_
    intro j
    have lane : r≠"candidate_vdiv" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (32 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "candidate_vpow_1" i ?_
    intro j
    have lane : r≠"candidate_vpow_1" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (33 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "candidate_vreciprocal" i ?_
    intro j
    have lane : r≠"candidate_vreciprocal" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (34 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=4) r "candidate_vmul" i ?_
    intro j
    have lane : r≠"candidate_vmul" ∨ i≠TileShape.linearIndex [4] (j,PUnit.unit) :=
      outside.2 (35 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=512) r "candidate_vmul_1" i ?_
    intro j
    have lane : r≠"candidate_vmul_1" ∨ i≠TileShape.linearIndex [512] (j,PUnit.unit) :=
      outside.2 (36 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vcat" i ?_
    intro j
    have lane : r≠"candidate_vcat" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (37 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vcos" i ?_
    intro j
    have lane : r≠"candidate_vcos" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (38 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_2" i ?_
    intro j
    have lane : r≠"candidate_vmul_2" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (39 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vto_copy_1" i ?_
    intro j
    have lane : r≠"candidate_vto_copy_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (40 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vcat_1" i ?_
    intro j
    have lane : r≠"candidate_vcat_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (41 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vsin" i ?_
    intro j
    have lane : r≠"candidate_vsin" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (42 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_3" i ?_
    intro j
    have lane : r≠"candidate_vmul_3" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (43 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vto_copy_2" i ?_
    intro j
    have lane : r≠"candidate_vto_copy_2" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (44 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vmul_5" i ?_
    intro j
    have lane : r≠"candidate_vmul_5" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (45 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vmul_6" i ?_
    intro j
    have lane : r≠"candidate_vmul_6" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (46 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vsub" i ?_
    intro j
    have lane : r≠"candidate_vsub" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (47 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vmul_7" i ?_
    intro j
    have lane : r≠"candidate_vmul_7" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (48 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vmul_8" i ?_
    intro j
    have lane : r≠"candidate_vmul_8" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (49 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=12288) r "candidate_vadd" i ?_
    intro j
    have lane : r≠"candidate_vadd" ∨ i≠TileShape.linearIndex [12288] (j,PUnit.unit) :=
      outside.2 (50 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=24576) r "candidate_vcat_2" i ?_
    intro j
    have lane : r≠"candidate_vcat_2" ∨ i≠TileShape.linearIndex [24576] (j,PUnit.unit) :=
      outside.2 (51 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=73728) r "candidate_vcat_3" i ?_
    intro j
    have lane : r≠"candidate_vcat_3" ∨ i≠TileShape.linearIndex [73728] (j,PUnit.unit) :=
      outside.2 (52 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_9" i ?_
    intro j
    have lane : r≠"candidate_vmul_9" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (53 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_10" i ?_
    intro j
    have lane : r≠"candidate_vmul_10" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (54 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vsub_1" i ?_
    intro j
    have lane : r≠"candidate_vsub_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (55 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_11" i ?_
    intro j
    have lane : r≠"candidate_vmul_11" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (56 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vmul_12" i ?_
    intro j
    have lane : r≠"candidate_vmul_12" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (57 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=1024) r "candidate_vadd_1" i ?_
    intro j
    have lane : r≠"candidate_vadd_1" ∨ i≠TileShape.linearIndex [1024] (j,PUnit.unit) :=
      outside.2 (58 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=2048) r "candidate_vcat_4" i ?_
    intro j
    have lane : r≠"candidate_vcat_4" ∨ i≠TileShape.linearIndex [2048] (j,PUnit.unit) :=
      outside.2 (59 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=73728) r "candidate_vcat_5" i ?_
    intro j
    have lane : r≠"candidate_vcat_5" ∨ i≠TileShape.linearIndex [73728] (j,PUnit.unit) :=
      outside.2 (60 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  · refine outside_of_lanes (n:=196608) r "candidate_vcat_6" i ?_
    intro j
    have lane : r≠"candidate_vcat_6" ∨ i≠TileShape.linearIndex [196608] (j,PUnit.unit) :=
      outside.2 (61 : Fin 62) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane

#axiomsClean capacities
#axiomsClean outside_io
end
end VeriTile.Triton.FP.MLARotary.Forward
