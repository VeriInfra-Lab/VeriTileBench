import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.IO

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.IO.FP.admissible α

structure Capacity (bounds : RegionName → Nat) : Prop where
  parameter0 : 256≤bounds "parameter0"
  parameter1 : 256≤bounds "parameter1"
  input0 : 262144≤bounds "input0"
  input1 : 256≤bounds "input1"
  out : 262144≤bounds "out"
  vge : 256≤bounds "vge"
  vwhere : 256≤bounds "vwhere"
  vwhere_1 : 256≤bounds "vwhere_1"
  vto_copy : 262144≤bounds "vto_copy"
  vmax_1_value : 256≤bounds "vmax_1_value"
  vmax_1_index : 256≤bounds "vmax_1_index"
  vsub : 262144≤bounds "vsub"
  vexp : 262144≤bounds "vexp"
  vsum_1 : 256≤bounds "vsum_1"
  vto_copy_1 : 256≤bounds "vto_copy_1"
  vwhere_3 : 256≤bounds "vwhere_3"
  vneg_1 : 256≤bounds "vneg_1"
  vneg_2 : 256≤bounds "vneg_2"
  vsub_3 : 262144≤bounds "vsub_3"
  vexp_1 : 262144≤bounds "vexp_1"
  vdiv : 256≤bounds "vdiv"
  vmul : 262144≤bounds "vmul"
  vneg_3 : 262144≤bounds "vneg_3"
  vsum_2 : 256≤bounds "vsum_2"
  vadd : 256≤bounds "vadd"
  vneg_4 : 262144≤bounds "vneg_4"
  vscatter_add : 256≤bounds "vscatter_add"
  vgather_1 : 256≤bounds "vgather_1"
  vadd_1 : 256≤bounds "vadd_1"
  vadd_2 : 262144≤bounds "vadd_2"
  vscatter : 262144≤bounds "vscatter"
  vgather_2 : 256≤bounds "vgather_2"
  vadd_3 : 256≤bounds "vadd_3"
  vadd_4 : 262144≤bounds "vadd_4"
  vscatter_1 : 262144≤bounds "vscatter_1"
  vto_copy_2 : 262144≤bounds "vto_copy_2"
  candidate_vge : 256≤bounds "candidate_vge"
  candidate_vwhere : 256≤bounds "candidate_vwhere"
  candidate_vto_copy : 262144≤bounds "candidate_vto_copy"
  candidate_vmax_1_value : 256≤bounds "candidate_vmax_1_value"
  candidate_vmax_1_index : 256≤bounds "candidate_vmax_1_index"
  candidate_vsub : 262144≤bounds "candidate_vsub"
  candidate_vexp : 262144≤bounds "candidate_vexp"
  candidate_vsum_1 : 256≤bounds "candidate_vsum_1"
  candidate_vto_copy_1 : 256≤bounds "candidate_vto_copy_1"
  candidate_vto_copy_2 : 262144≤bounds "candidate_vto_copy_2"
  candidate_vsub_3 : 262144≤bounds "candidate_vsub_3"
  candidate_vexp_1 : 262144≤bounds "candidate_vexp_1"
  candidate_vdiv : 262144≤bounds "candidate_vdiv"
  candidate_veq : 262144≤bounds "candidate_veq"
  candidate_vsub_4 : 262144≤bounds "candidate_vsub_4"
  candidate_vwhere_3 : 262144≤bounds "candidate_vwhere_3"
  candidate_vne_1 : 256≤bounds "candidate_vne_1"
  candidate_vmul : 262144≤bounds "candidate_vmul"
  candidate_vwhere_4 : 262144≤bounds "candidate_vwhere_4"
  candidate_vto_copy_3 : 262144≤bounds "candidate_vto_copy_3"

theorem capacities (bounds : RegionName → Nat) (vals : (interface Carrier).Inputs)
    (bounded : (interface Carrier).InBounds bounds vals) : Capacity bounds := by
  constructor
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "parameter0" :=
      bounded.2.1 (0 : Fin 4) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "parameter1" :=
      bounded.2.1 (1 : Fin 4) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "input0" :=
      bounded.2.1 (2 : Fin 4) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "input1" :=
      bounded.2.1 (3 : Fin 4) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "out" :=
      bounded.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vge" :=
      bounded.2.2.2 (0 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere" :=
      bounded.2.2.2 (1 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere_1" :=
      bounded.2.2.2 (2 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vto_copy" :=
      bounded.2.2.2 (3 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vmax_1_value" :=
      bounded.2.2.2 (4 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vmax_1_index" :=
      bounded.2.2.2 (5 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vsub" :=
      bounded.2.2.2 (6 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vexp" :=
      bounded.2.2.2 (7 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vsum_1" :=
      bounded.2.2.2 (8 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vto_copy_1" :=
      bounded.2.2.2 (9 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere_3" :=
      bounded.2.2.2 (10 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vneg_1" :=
      bounded.2.2.2 (11 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vneg_2" :=
      bounded.2.2.2 (12 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vsub_3" :=
      bounded.2.2.2 (13 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vexp_1" :=
      bounded.2.2.2 (14 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vdiv" :=
      bounded.2.2.2 (15 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vmul" :=
      bounded.2.2.2 (16 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vneg_3" :=
      bounded.2.2.2 (17 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vsum_2" :=
      bounded.2.2.2 (18 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vadd" :=
      bounded.2.2.2 (19 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vneg_4" :=
      bounded.2.2.2 (20 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vscatter_add" :=
      bounded.2.2.2 (21 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vgather_1" :=
      bounded.2.2.2 (22 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vadd_1" :=
      bounded.2.2.2 (23 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vadd_2" :=
      bounded.2.2.2 (24 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vscatter" :=
      bounded.2.2.2 (25 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vgather_2" :=
      bounded.2.2.2 (26 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vadd_3" :=
      bounded.2.2.2 (27 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vadd_4" :=
      bounded.2.2.2 (28 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vscatter_1" :=
      bounded.2.2.2 (29 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vto_copy_2" :=
      bounded.2.2.2 (30 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vge" :=
      bounded.2.2.2 (31 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vwhere" :=
      bounded.2.2.2 (32 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vto_copy" :=
      bounded.2.2.2 (33 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vmax_1_value" :=
      bounded.2.2.2 (34 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vmax_1_index" :=
      bounded.2.2.2 (35 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vsub" :=
      bounded.2.2.2 (36 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vexp" :=
      bounded.2.2.2 (37 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vsum_1" :=
      bounded.2.2.2 (38 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vto_copy_1" :=
      bounded.2.2.2 (39 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vto_copy_2" :=
      bounded.2.2.2 (40 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vsub_3" :=
      bounded.2.2.2 (41 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vexp_1" :=
      bounded.2.2.2 (42 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vdiv" :=
      bounded.2.2.2 (43 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_veq" :=
      bounded.2.2.2 (44 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vsub_4" :=
      bounded.2.2.2 (45 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vwhere_3" :=
      bounded.2.2.2 (46 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vne_1" :=
      bounded.2.2.2 (47 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vmul" :=
      bounded.2.2.2 (48 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vwhere_4" :=
      bounded.2.2.2 (49 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vto_copy_3" :=
      bounded.2.2.2 (50 : Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

structure Exterior (region : RegionName) (off : Nat) : Prop where
  out : region≠"out" ∨ 262144≤off
  vge : region≠"vge" ∨ 256≤off
  vwhere : region≠"vwhere" ∨ 256≤off
  vwhere_1 : region≠"vwhere_1" ∨ 256≤off
  vto_copy : region≠"vto_copy" ∨ 262144≤off
  vmax_1_value : region≠"vmax_1_value" ∨ 256≤off
  vmax_1_index : region≠"vmax_1_index" ∨ 256≤off
  vsub : region≠"vsub" ∨ 262144≤off
  vexp : region≠"vexp" ∨ 262144≤off
  vsum_1 : region≠"vsum_1" ∨ 256≤off
  vto_copy_1 : region≠"vto_copy_1" ∨ 256≤off
  vwhere_3 : region≠"vwhere_3" ∨ 256≤off
  vneg_1 : region≠"vneg_1" ∨ 256≤off
  vneg_2 : region≠"vneg_2" ∨ 256≤off
  vsub_3 : region≠"vsub_3" ∨ 262144≤off
  vexp_1 : region≠"vexp_1" ∨ 262144≤off
  vdiv : region≠"vdiv" ∨ 256≤off
  vmul : region≠"vmul" ∨ 262144≤off
  vneg_3 : region≠"vneg_3" ∨ 262144≤off
  vsum_2 : region≠"vsum_2" ∨ 256≤off
  vadd : region≠"vadd" ∨ 256≤off
  vneg_4 : region≠"vneg_4" ∨ 262144≤off
  vscatter_add : region≠"vscatter_add" ∨ 256≤off
  vgather_1 : region≠"vgather_1" ∨ 256≤off
  vadd_1 : region≠"vadd_1" ∨ 256≤off
  vadd_2 : region≠"vadd_2" ∨ 262144≤off
  vscatter : region≠"vscatter" ∨ 262144≤off
  vgather_2 : region≠"vgather_2" ∨ 256≤off
  vadd_3 : region≠"vadd_3" ∨ 256≤off
  vadd_4 : region≠"vadd_4" ∨ 262144≤off
  vscatter_1 : region≠"vscatter_1" ∨ 262144≤off
  vto_copy_2 : region≠"vto_copy_2" ∨ 262144≤off
  candidate_vge : region≠"candidate_vge" ∨ 256≤off
  candidate_vwhere : region≠"candidate_vwhere" ∨ 256≤off
  candidate_vto_copy : region≠"candidate_vto_copy" ∨ 262144≤off
  candidate_vmax_1_value : region≠"candidate_vmax_1_value" ∨ 256≤off
  candidate_vmax_1_index : region≠"candidate_vmax_1_index" ∨ 256≤off
  candidate_vsub : region≠"candidate_vsub" ∨ 262144≤off
  candidate_vexp : region≠"candidate_vexp" ∨ 262144≤off
  candidate_vsum_1 : region≠"candidate_vsum_1" ∨ 256≤off
  candidate_vto_copy_1 : region≠"candidate_vto_copy_1" ∨ 256≤off
  candidate_vto_copy_2 : region≠"candidate_vto_copy_2" ∨ 262144≤off
  candidate_vsub_3 : region≠"candidate_vsub_3" ∨ 262144≤off
  candidate_vexp_1 : region≠"candidate_vexp_1" ∨ 262144≤off
  candidate_vdiv : region≠"candidate_vdiv" ∨ 262144≤off
  candidate_veq : region≠"candidate_veq" ∨ 262144≤off
  candidate_vsub_4 : region≠"candidate_vsub_4" ∨ 262144≤off
  candidate_vwhere_3 : region≠"candidate_vwhere_3" ∨ 262144≤off
  candidate_vne_1 : region≠"candidate_vne_1" ∨ 256≤off
  candidate_vmul : region≠"candidate_vmul" ∨ 262144≤off
  candidate_vwhere_4 : region≠"candidate_vwhere_4" ∨ 262144≤off
  candidate_vto_copy_3 : region≠"candidate_vto_copy_3" ∨ 262144≤off

theorem outside_all (vals : (interface Carrier).Inputs) (region : RegionName) (off : Nat)
    (outside : (interface Carrier).Outside vals region off) : Exterior region off := by
  constructor
  · apply outside_of_lanes (n:=262144) region "out" off
    intro j
    have h : region≠"out" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.1 (0:Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vge" off
    intro j
    have h : region≠"vge" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (0:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere" off
    intro j
    have h : region≠"vwhere" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (1:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere_1" off
    intro j
    have h : region≠"vwhere_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (2:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vto_copy" off
    intro j
    have h : region≠"vto_copy" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (3:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vmax_1_value" off
    intro j
    have h : region≠"vmax_1_value" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (4:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vmax_1_index" off
    intro j
    have h : region≠"vmax_1_index" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (5:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vsub" off
    intro j
    have h : region≠"vsub" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (6:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vexp" off
    intro j
    have h : region≠"vexp" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (7:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vsum_1" off
    intro j
    have h : region≠"vsum_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (8:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vto_copy_1" off
    intro j
    have h : region≠"vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (9:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere_3" off
    intro j
    have h : region≠"vwhere_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (10:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vneg_1" off
    intro j
    have h : region≠"vneg_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (11:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vneg_2" off
    intro j
    have h : region≠"vneg_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (12:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vsub_3" off
    intro j
    have h : region≠"vsub_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (13:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vexp_1" off
    intro j
    have h : region≠"vexp_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (14:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vdiv" off
    intro j
    have h : region≠"vdiv" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (15:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vmul" off
    intro j
    have h : region≠"vmul" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (16:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vneg_3" off
    intro j
    have h : region≠"vneg_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (17:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vsum_2" off
    intro j
    have h : region≠"vsum_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (18:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vadd" off
    intro j
    have h : region≠"vadd" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (19:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vneg_4" off
    intro j
    have h : region≠"vneg_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (20:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vscatter_add" off
    intro j
    have h : region≠"vscatter_add" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (21:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vgather_1" off
    intro j
    have h : region≠"vgather_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (22:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vadd_1" off
    intro j
    have h : region≠"vadd_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (23:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vadd_2" off
    intro j
    have h : region≠"vadd_2" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (24:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vscatter" off
    intro j
    have h : region≠"vscatter" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (25:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vgather_2" off
    intro j
    have h : region≠"vgather_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (26:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vadd_3" off
    intro j
    have h : region≠"vadd_3" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (27:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vadd_4" off
    intro j
    have h : region≠"vadd_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (28:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vscatter_1" off
    intro j
    have h : region≠"vscatter_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (29:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vto_copy_2" off
    intro j
    have h : region≠"vto_copy_2" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (30:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vge" off
    intro j
    have h : region≠"candidate_vge" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (31:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vwhere" off
    intro j
    have h : region≠"candidate_vwhere" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (32:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vto_copy" off
    intro j
    have h : region≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (33:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vmax_1_value" off
    intro j
    have h : region≠"candidate_vmax_1_value" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (34:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vmax_1_index" off
    intro j
    have h : region≠"candidate_vmax_1_index" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (35:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vsub" off
    intro j
    have h : region≠"candidate_vsub" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (36:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vexp" off
    intro j
    have h : region≠"candidate_vexp" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (37:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vsum_1" off
    intro j
    have h : region≠"candidate_vsum_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (38:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vto_copy_1" off
    intro j
    have h : region≠"candidate_vto_copy_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (39:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vto_copy_2" off
    intro j
    have h : region≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (40:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vsub_3" off
    intro j
    have h : region≠"candidate_vsub_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (41:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vexp_1" off
    intro j
    have h : region≠"candidate_vexp_1" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (42:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vdiv" off
    intro j
    have h : region≠"candidate_vdiv" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (43:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_veq" off
    intro j
    have h : region≠"candidate_veq" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (44:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vsub_4" off
    intro j
    have h : region≠"candidate_vsub_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (45:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vwhere_3" off
    intro j
    have h : region≠"candidate_vwhere_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (46:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vne_1" off
    intro j
    have h : region≠"candidate_vne_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (47:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vmul" off
    intro j
    have h : region≠"candidate_vmul" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (48:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vwhere_4" off
    intro j
    have h : region≠"candidate_vwhere_4" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (49:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vto_copy_3" off
    intro j
    have h : region≠"candidate_vto_copy_3" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (50:Fin 51) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem typed_label (vals : (interface Carrier).Inputs) (seed : State Carrier)
    (input : (interface Carrier).InputCells vals seed) (j : Fin 256) :
    seed.mem "parameter0" j.val = Cell.mk .int (vals (0 : Fin 4) (j,PUnit.unit)) := by
  have h := input (0 : Fin 4) (j,PUnit.unit) trivial
  change seed.mem "parameter0" (TileShape.linearIndex [256] (j,PUnit.unit)) =
    Cell.mk .int (vals (0 : Fin 4) (j,PUnit.unit)) at h
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outside_all
#axiomsClean typed_label
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
