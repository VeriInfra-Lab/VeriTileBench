import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.IO

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.IO.FP.admissible α

structure Capacity (bounds : RegionName → Nat) : Prop where
  parameter0 : 256≤bounds "parameter0"
  parameter1 : 256≤bounds "parameter1"
  input0 : 262144≤bounds "input0"
  out : 256≤bounds "out"
  vge : 256≤bounds "vge"
  vwhere : 256≤bounds "vwhere"
  vwhere_1 : 256≤bounds "vwhere_1"
  vto_copy : 262144≤bounds "vto_copy"
  vmax_1_value : 256≤bounds "vmax_1_value"
  vmax_1_index : 256≤bounds "vmax_1_index"
  vsub : 262144≤bounds "vsub"
  vexp : 262144≤bounds "vexp"
  vsum_1 : 256≤bounds "vsum_1"
  vlog : 256≤bounds "vlog"
  vgather : 256≤bounds "vgather"
  vsub_1 : 256≤bounds "vsub_1"
  vsub_2 : 256≤bounds "vsub_2"
  vneg : 256≤bounds "vneg"
  vwhere_2 : 256≤bounds "vwhere_2"
  candidate_vge : 256≤bounds "candidate_vge"
  candidate_vwhere : 256≤bounds "candidate_vwhere"
  candidate_vto_copy : 262144≤bounds "candidate_vto_copy"
  candidate_vne : 256≤bounds "candidate_vne"
  candidate_vmax_1_value : 256≤bounds "candidate_vmax_1_value"
  candidate_vmax_1_index : 256≤bounds "candidate_vmax_1_index"
  candidate_vsub : 262144≤bounds "candidate_vsub"
  candidate_vexp : 262144≤bounds "candidate_vexp"
  candidate_vsum_1 : 256≤bounds "candidate_vsum_1"
  candidate_vclamp_min : 256≤bounds "candidate_vclamp_min"
  candidate_vgather : 256≤bounds "candidate_vgather"
  candidate_vsub_1 : 256≤bounds "candidate_vsub_1"
  candidate_vlog : 256≤bounds "candidate_vlog"
  candidate_vsub_2 : 256≤bounds "candidate_vsub_2"
  candidate_vneg : 256≤bounds "candidate_vneg"
  candidate_vwhere_2 : 256≤bounds "candidate_vwhere_2"

theorem capacities (bounds : RegionName → Nat) (vals : (interface Carrier).Inputs)
    (bounded : (interface Carrier).InBounds bounds vals) : Capacity bounds := by
  constructor
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "parameter0" :=
      bounded.2.1 (0 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "parameter1" :=
      bounded.2.1 (1 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "input0" :=
      bounded.2.1 (2 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "out" :=
      bounded.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vge" :=
      bounded.2.2.2 (0 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere" :=
      bounded.2.2.2 (1 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere_1" :=
      bounded.2.2.2 (2 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vto_copy" :=
      bounded.2.2.2 (3 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vmax_1_value" :=
      bounded.2.2.2 (4 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vmax_1_index" :=
      bounded.2.2.2 (5 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vsub" :=
      bounded.2.2.2 (6 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "vexp" :=
      bounded.2.2.2 (7 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vsum_1" :=
      bounded.2.2.2 (8 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vlog" :=
      bounded.2.2.2 (9 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vgather" :=
      bounded.2.2.2 (10 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vsub_1" :=
      bounded.2.2.2 (11 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vsub_2" :=
      bounded.2.2.2 (12 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vneg" :=
      bounded.2.2.2 (13 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "vwhere_2" :=
      bounded.2.2.2 (14 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vge" :=
      bounded.2.2.2 (15 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vwhere" :=
      bounded.2.2.2 (16 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vto_copy" :=
      bounded.2.2.2 (17 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vne" :=
      bounded.2.2.2 (18 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vmax_1_value" :=
      bounded.2.2.2 (19 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vmax_1_index" :=
      bounded.2.2.2 (20 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vsub" :=
      bounded.2.2.2 (21 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [262144] (j,PUnit.unit)<bounds "candidate_vexp" :=
      bounded.2.2.2 (22 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vsum_1" :=
      bounded.2.2.2 (23 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vclamp_min" :=
      bounded.2.2.2 (24 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vgather" :=
      bounded.2.2.2 (25 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vsub_1" :=
      bounded.2.2.2 (26 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vlog" :=
      bounded.2.2.2 (27 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vsub_2" :=
      bounded.2.2.2 (28 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vneg" :=
      bounded.2.2.2 (29 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes
    intro j
    have h : TileShape.linearIndex [256] (j,PUnit.unit)<bounds "candidate_vwhere_2" :=
      bounded.2.2.2 (30 : Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

structure Exterior (region : RegionName) (off : Nat) : Prop where
  out : region≠"out" ∨ 256≤off
  vge : region≠"vge" ∨ 256≤off
  vwhere : region≠"vwhere" ∨ 256≤off
  vwhere_1 : region≠"vwhere_1" ∨ 256≤off
  vto_copy : region≠"vto_copy" ∨ 262144≤off
  vmax_1_value : region≠"vmax_1_value" ∨ 256≤off
  vmax_1_index : region≠"vmax_1_index" ∨ 256≤off
  vsub : region≠"vsub" ∨ 262144≤off
  vexp : region≠"vexp" ∨ 262144≤off
  vsum_1 : region≠"vsum_1" ∨ 256≤off
  vlog : region≠"vlog" ∨ 256≤off
  vgather : region≠"vgather" ∨ 256≤off
  vsub_1 : region≠"vsub_1" ∨ 256≤off
  vsub_2 : region≠"vsub_2" ∨ 256≤off
  vneg : region≠"vneg" ∨ 256≤off
  vwhere_2 : region≠"vwhere_2" ∨ 256≤off
  candidate_vge : region≠"candidate_vge" ∨ 256≤off
  candidate_vwhere : region≠"candidate_vwhere" ∨ 256≤off
  candidate_vto_copy : region≠"candidate_vto_copy" ∨ 262144≤off
  candidate_vne : region≠"candidate_vne" ∨ 256≤off
  candidate_vmax_1_value : region≠"candidate_vmax_1_value" ∨ 256≤off
  candidate_vmax_1_index : region≠"candidate_vmax_1_index" ∨ 256≤off
  candidate_vsub : region≠"candidate_vsub" ∨ 262144≤off
  candidate_vexp : region≠"candidate_vexp" ∨ 262144≤off
  candidate_vsum_1 : region≠"candidate_vsum_1" ∨ 256≤off
  candidate_vclamp_min : region≠"candidate_vclamp_min" ∨ 256≤off
  candidate_vgather : region≠"candidate_vgather" ∨ 256≤off
  candidate_vsub_1 : region≠"candidate_vsub_1" ∨ 256≤off
  candidate_vlog : region≠"candidate_vlog" ∨ 256≤off
  candidate_vsub_2 : region≠"candidate_vsub_2" ∨ 256≤off
  candidate_vneg : region≠"candidate_vneg" ∨ 256≤off
  candidate_vwhere_2 : region≠"candidate_vwhere_2" ∨ 256≤off

theorem outside_all (vals : (interface Carrier).Inputs) (region : RegionName) (off : Nat)
    (outside : (interface Carrier).Outside vals region off) : Exterior region off := by
  constructor
  · apply outside_of_lanes (n:=256) region "out" off
    intro j
    have h : region≠"out" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.1 (0:Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vge" off
    intro j
    have h : region≠"vge" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (0:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere" off
    intro j
    have h : region≠"vwhere" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (1:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere_1" off
    intro j
    have h : region≠"vwhere_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (2:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vto_copy" off
    intro j
    have h : region≠"vto_copy" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (3:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vmax_1_value" off
    intro j
    have h : region≠"vmax_1_value" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (4:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vmax_1_index" off
    intro j
    have h : region≠"vmax_1_index" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (5:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vsub" off
    intro j
    have h : region≠"vsub" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (6:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "vexp" off
    intro j
    have h : region≠"vexp" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (7:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vsum_1" off
    intro j
    have h : region≠"vsum_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (8:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vlog" off
    intro j
    have h : region≠"vlog" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (9:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vgather" off
    intro j
    have h : region≠"vgather" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (10:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vsub_1" off
    intro j
    have h : region≠"vsub_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (11:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vsub_2" off
    intro j
    have h : region≠"vsub_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (12:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vneg" off
    intro j
    have h : region≠"vneg" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (13:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "vwhere_2" off
    intro j
    have h : region≠"vwhere_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (14:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vge" off
    intro j
    have h : region≠"candidate_vge" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (15:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vwhere" off
    intro j
    have h : region≠"candidate_vwhere" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (16:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vto_copy" off
    intro j
    have h : region≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (17:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vne" off
    intro j
    have h : region≠"candidate_vne" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (18:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vmax_1_value" off
    intro j
    have h : region≠"candidate_vmax_1_value" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (19:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vmax_1_index" off
    intro j
    have h : region≠"candidate_vmax_1_index" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (20:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vsub" off
    intro j
    have h : region≠"candidate_vsub" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (21:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=262144) region "candidate_vexp" off
    intro j
    have h : region≠"candidate_vexp" ∨ off≠TileShape.linearIndex [262144] (j,PUnit.unit) :=
      outside.2 (22:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vsum_1" off
    intro j
    have h : region≠"candidate_vsum_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (23:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vclamp_min" off
    intro j
    have h : region≠"candidate_vclamp_min" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (24:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vgather" off
    intro j
    have h : region≠"candidate_vgather" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (25:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vsub_1" off
    intro j
    have h : region≠"candidate_vsub_1" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (26:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vlog" off
    intro j
    have h : region≠"candidate_vlog" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (27:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vsub_2" off
    intro j
    have h : region≠"candidate_vsub_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (28:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vneg" off
    intro j
    have h : region≠"candidate_vneg" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (29:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply outside_of_lanes (n:=256) region "candidate_vwhere_2" off
    intro j
    have h : region≠"candidate_vwhere_2" ∨ off≠TileShape.linearIndex [256] (j,PUnit.unit) :=
      outside.2 (30:Fin 31) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem typed_label (vals : (interface Carrier).Inputs) (seed : State Carrier)
    (input : (interface Carrier).InputCells vals seed) (j : Fin 256) :
    seed.mem "parameter0" j.val = Cell.mk .int (vals (0 : Fin 3) (j,PUnit.unit)) := by
  have h := input (0 : Fin 3) (j,PUnit.unit) trivial
  change seed.mem "parameter0" (TileShape.linearIndex [256] (j,PUnit.unit)) =
    Cell.mk .int (vals (0 : Fin 3) (j,PUnit.unit)) at h
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outside_all
#axiomsClean typed_label
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
