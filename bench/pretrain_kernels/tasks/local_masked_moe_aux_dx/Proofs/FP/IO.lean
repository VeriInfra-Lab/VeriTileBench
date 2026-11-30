import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.IO
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.Execution

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

open FP.DenseRoundtrip

abbrev interface := IO.FP.io Word

private theorem space_constantf1ebabb642 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 4 ≤ bounds "constantf1ebabb642" := by
  apply bound_of_lanes (n := 4)
  intro i
  have h : TileShape.linearIndex [4] (i, PUnit.unit) < bounds "constantf1ebabb642" :=
    valid.2.1 (0 : Fin 2) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_input0 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "input0" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "input0" :=
    valid.2.1 (1 : Fin 2) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_out {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "out" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "out" :=
    valid.2.2.1 (0 : Fin 1) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_literal_nan {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "literal_nan" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "literal_nan" :=
    valid.2.2.2 (0 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vge {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "vge" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "vge" :=
    valid.2.2.2 (1 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vto_copy {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vto_copy" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vto_copy" :=
    valid.2.2.2 (2 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsigmoid {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vsigmoid" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vsigmoid" :=
    valid.2.2.2 (3 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "vsum_1" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "vsum_1" :=
    valid.2.2.2 (4 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vadd {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "vadd" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "vadd" :=
    valid.2.2.2 (5 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vdiv {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vdiv" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vdiv" :=
    valid.2.2.2 (6 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_visnan {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "visnan" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "visnan" :=
    valid.2.2.2 (7 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vwhere {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vwhere" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vwhere" :=
    valid.2.2.2 (8 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsort_value {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vsort_value" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vsort_value" :=
    valid.2.2.2 (9 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsort_index {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vsort_index" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vsort_index" :=
    valid.2.2.2 (10 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vto_copy_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vto_copy_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vto_copy_1" :=
    valid.2.2.2 (11 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vscatter {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vscatter" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vscatter" :=
    valid.2.2.2 (12 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vto_copy_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vto_copy_2" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vto_copy_2" :=
    valid.2.2.2 (13 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vbitwise_not {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "vbitwise_not" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "vbitwise_not" :=
    valid.2.2.2 (14 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vbitwise_and {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vbitwise_and" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vbitwise_and" :=
    valid.2.2.2 (15 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vmul" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vmul" :=
    valid.2.2.2 (16 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "vsum_2" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "vsum_2" :=
    valid.2.2.2 (17 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vsum_3" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vsum_3" :=
    valid.2.2.2 (18 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vfloor_divide {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vfloor_divide" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vfloor_divide" :=
    valid.2.2.2 (19 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vclamp_min {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vclamp_min" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vclamp_min" :=
    valid.2.2.2 (20 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_4 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "vsum_4" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "vsum_4" :=
    valid.2.2.2 (21 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "vmul_1" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "vmul_1" :=
    valid.2.2.2 (22 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_5 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vsum_5" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vsum_5" :=
    valid.2.2.2 (23 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vmul_2" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vmul_2" :=
    valid.2.2.2 (24 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vmul_3" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vmul_3" :=
    valid.2.2.2 (25 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vreciprocal {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vreciprocal" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vreciprocal" :=
    valid.2.2.2 (26 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_4 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vmul_4" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vmul_4" :=
    valid.2.2.2 (27 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_5 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vmul_5" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vmul_5" :=
    valid.2.2.2 (28 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_6 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "vmul_6" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "vmul_6" :=
    valid.2.2.2 (29 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_7 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "vmul_7" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "vmul_7" :=
    valid.2.2.2 (30 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_8 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vmul_8" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vmul_8" :=
    valid.2.2.2 (31 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vdiv_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vdiv_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vdiv_1" :=
    valid.2.2.2 (32 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vdiv_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vdiv_2" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vdiv_2" :=
    valid.2.2.2 (33 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vneg {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vneg" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vneg" :=
    valid.2.2.2 (34 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vmul_9 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vmul_9" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vmul_9" :=
    valid.2.2.2 (35 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vdiv_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vdiv_3" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vdiv_3" :=
    valid.2.2.2 (36 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsum_6 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "vsum_6" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "vsum_6" :=
    valid.2.2.2 (37 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vadd_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vadd_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vadd_1" :=
    valid.2.2.2 (38 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vsigmoid_backward {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vsigmoid_backward" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vsigmoid_backward" :=
    valid.2.2.2 (39 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_vto_copy_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "vto_copy_3" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "vto_copy_3" :=
    valid.2.2.2 (40 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_literal_nan {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_literal_nan" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_literal_nan" :=
    valid.2.2.2 (41 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vge {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "candidate_vge" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "candidate_vge" :=
    valid.2.2.2 (42 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vto_copy {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vto_copy" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vto_copy" :=
    valid.2.2.2 (43 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsigmoid {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vsigmoid" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vsigmoid" :=
    valid.2.2.2 (44 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "candidate_vsum_1" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "candidate_vsum_1" :=
    valid.2.2.2 (45 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vadd {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "candidate_vadd" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "candidate_vadd" :=
    valid.2.2.2 (46 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vdiv {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vdiv" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vdiv" :=
    valid.2.2.2 (47 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_visnan {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_visnan" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_visnan" :=
    valid.2.2.2 (48 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vwhere {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vwhere" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vwhere" :=
    valid.2.2.2 (49 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsort_value {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vsort_value" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vsort_value" :=
    valid.2.2.2 (50 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsort_index {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vsort_index" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vsort_index" :=
    valid.2.2.2 (51 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vto_copy_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vto_copy_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vto_copy_1" :=
    valid.2.2.2 (52 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vscatter {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vscatter" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vscatter" :=
    valid.2.2.2 (53 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vto_copy_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vto_copy_2" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vto_copy_2" :=
    valid.2.2.2 (54 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vbitwise_not {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "candidate_vbitwise_not" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "candidate_vbitwise_not" :=
    valid.2.2.2 (55 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vmul" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vmul" :=
    valid.2.2.2 (56 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vmul_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vmul_1" :=
    valid.2.2.2 (57 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "candidate_vsum_2" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "candidate_vsum_2" :=
    valid.2.2.2 (58 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vsum_3" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vsum_3" :=
    valid.2.2.2 (59 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vfloor_divide {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vfloor_divide" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vfloor_divide" :=
    valid.2.2.2 (60 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vclamp_min {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vclamp_min" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vclamp_min" :=
    valid.2.2.2 (61 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_4 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vsum_4" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vsum_4" :=
    valid.2.2.2 (62 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vfloor_divide_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vfloor_divide_1" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vfloor_divide_1" :=
    valid.2.2.2 (63 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vclamp_min_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vclamp_min_1" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vclamp_min_1" :=
    valid.2.2.2 (64 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_5 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "candidate_vsum_5" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "candidate_vsum_5" :=
    valid.2.2.2 (65 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "candidate_vmul_2" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "candidate_vmul_2" :=
    valid.2.2.2 (66 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_6 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vsum_6" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vsum_6" :=
    valid.2.2.2 (67 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vmul_3" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vmul_3" :=
    valid.2.2.2 (68 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_4 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vmul_4" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vmul_4" :=
    valid.2.2.2 (69 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vreciprocal {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vreciprocal" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vreciprocal" :=
    valid.2.2.2 (70 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_5 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vmul_5" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vmul_5" :=
    valid.2.2.2 (71 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_6 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vmul_6" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vmul_6" :=
    valid.2.2.2 (72 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_7 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 1 ≤ bounds "candidate_vmul_7" := by
  apply bound_of_lanes (n := 1)
  intro i
  have h : TileShape.linearIndex [1] (i, PUnit.unit) < bounds "candidate_vmul_7" :=
    valid.2.2.2 (73 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_8 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 16 ≤ bounds "candidate_vmul_8" := by
  apply bound_of_lanes (n := 16)
  intro i
  have h : TileShape.linearIndex [16] (i, PUnit.unit) < bounds "candidate_vmul_8" :=
    valid.2.2.2 (74 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_9 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vmul_9" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vmul_9" :=
    valid.2.2.2 (75 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vdiv_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vdiv_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vdiv_1" :=
    valid.2.2.2 (76 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vdiv_2 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vdiv_2" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vdiv_2" :=
    valid.2.2.2 (77 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vneg {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vneg" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vneg" :=
    valid.2.2.2 (78 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vmul_10 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vmul_10" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vmul_10" :=
    valid.2.2.2 (79 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vdiv_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vdiv_3" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vdiv_3" :=
    valid.2.2.2 (80 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsum_7 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 32 ≤ bounds "candidate_vsum_7" := by
  apply bound_of_lanes (n := 32)
  intro i
  have h : TileShape.linearIndex [32] (i, PUnit.unit) < bounds "candidate_vsum_7" :=
    valid.2.2.2 (81 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vadd_1 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vadd_1" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vadd_1" :=
    valid.2.2.2 (82 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vsigmoid_backward {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vsigmoid_backward" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vsigmoid_backward" :=
    valid.2.2.2 (83 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

private theorem space_candidate_vto_copy_3 {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : 512 ≤ bounds "candidate_vto_copy_3" := by
  apply bound_of_lanes (n := 512)
  intro i
  have h : TileShape.linearIndex [512] (i, PUnit.unit) < bounds "candidate_vto_copy_3" :=
    valid.2.2.2 (84 : Fin 85) (i, PUnit.unit) trivial
  simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

theorem all_capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : RemainingCaps bounds where
  dense := {
    constantf1ebabb642 := space_constantf1ebabb642 valid
    input0 := space_input0 valid
    literal_nan := space_literal_nan valid
    vge := space_vge valid
    vto_copy := space_vto_copy valid
    vsigmoid := space_vsigmoid valid
    vsum_1 := space_vsum_1 valid
    vadd := space_vadd valid
    vdiv := space_vdiv valid
    visnan := space_visnan valid
    vwhere := space_vwhere valid
    candidate_literal_nan := space_candidate_literal_nan valid
    candidate_vge := space_candidate_vge valid
    candidate_vto_copy := space_candidate_vto_copy valid
    candidate_vsigmoid := space_candidate_vsigmoid valid
    candidate_vsum_1 := space_candidate_vsum_1 valid
    candidate_vadd := space_candidate_vadd valid
    candidate_vdiv := space_candidate_vdiv valid
    candidate_visnan := space_candidate_visnan valid
    candidate_vwhere := space_candidate_vwhere valid
  }
  norm := ⟨space_vsum_2 valid, space_candidate_vsum_2 valid, space_vsum_3 valid, space_vfloor_divide valid, space_vclamp_min valid, space_candidate_vsum_3 valid, space_candidate_vfloor_divide valid, space_candidate_vclamp_min valid, space_candidate_vsum_4 valid, space_candidate_vfloor_divide_1 valid, space_candidate_vclamp_min_1 valid⟩
  out := space_out valid
  literal_nan := space_literal_nan valid
  vge := space_vge valid
  vto_copy := space_vto_copy valid
  vsigmoid := space_vsigmoid valid
  vsum_1 := space_vsum_1 valid
  vadd := space_vadd valid
  vdiv := space_vdiv valid
  visnan := space_visnan valid
  vwhere := space_vwhere valid
  vsort_value := space_vsort_value valid
  vsort_index := space_vsort_index valid
  vto_copy_1 := space_vto_copy_1 valid
  vscatter := space_vscatter valid
  vto_copy_2 := space_vto_copy_2 valid
  vbitwise_not := space_vbitwise_not valid
  vbitwise_and := space_vbitwise_and valid
  vmul := space_vmul valid
  vsum_2 := space_vsum_2 valid
  vsum_3 := space_vsum_3 valid
  vfloor_divide := space_vfloor_divide valid
  vclamp_min := space_vclamp_min valid
  vsum_4 := space_vsum_4 valid
  vmul_1 := space_vmul_1 valid
  vsum_5 := space_vsum_5 valid
  vmul_2 := space_vmul_2 valid
  vmul_3 := space_vmul_3 valid
  vreciprocal := space_vreciprocal valid
  vmul_4 := space_vmul_4 valid
  vmul_5 := space_vmul_5 valid
  vmul_6 := space_vmul_6 valid
  vmul_7 := space_vmul_7 valid
  vmul_8 := space_vmul_8 valid
  vdiv_1 := space_vdiv_1 valid
  vdiv_2 := space_vdiv_2 valid
  vneg := space_vneg valid
  vmul_9 := space_vmul_9 valid
  vdiv_3 := space_vdiv_3 valid
  vsum_6 := space_vsum_6 valid
  vadd_1 := space_vadd_1 valid
  vsigmoid_backward := space_vsigmoid_backward valid
  vto_copy_3 := space_vto_copy_3 valid
  candidate_literal_nan := space_candidate_literal_nan valid
  candidate_vge := space_candidate_vge valid
  candidate_vto_copy := space_candidate_vto_copy valid
  candidate_vsigmoid := space_candidate_vsigmoid valid
  candidate_vsum_1 := space_candidate_vsum_1 valid
  candidate_vadd := space_candidate_vadd valid
  candidate_vdiv := space_candidate_vdiv valid
  candidate_visnan := space_candidate_visnan valid
  candidate_vwhere := space_candidate_vwhere valid
  candidate_vsort_value := space_candidate_vsort_value valid
  candidate_vsort_index := space_candidate_vsort_index valid
  candidate_vto_copy_1 := space_candidate_vto_copy_1 valid
  candidate_vscatter := space_candidate_vscatter valid
  candidate_vto_copy_2 := space_candidate_vto_copy_2 valid
  candidate_vbitwise_not := space_candidate_vbitwise_not valid
  candidate_vmul := space_candidate_vmul valid
  candidate_vmul_1 := space_candidate_vmul_1 valid
  candidate_vsum_2 := space_candidate_vsum_2 valid
  candidate_vsum_3 := space_candidate_vsum_3 valid
  candidate_vfloor_divide := space_candidate_vfloor_divide valid
  candidate_vclamp_min := space_candidate_vclamp_min valid
  candidate_vsum_4 := space_candidate_vsum_4 valid
  candidate_vfloor_divide_1 := space_candidate_vfloor_divide_1 valid
  candidate_vclamp_min_1 := space_candidate_vclamp_min_1 valid
  candidate_vsum_5 := space_candidate_vsum_5 valid
  candidate_vmul_2 := space_candidate_vmul_2 valid
  candidate_vsum_6 := space_candidate_vsum_6 valid
  candidate_vmul_3 := space_candidate_vmul_3 valid
  candidate_vmul_4 := space_candidate_vmul_4 valid
  candidate_vreciprocal := space_candidate_vreciprocal valid
  candidate_vmul_5 := space_candidate_vmul_5 valid
  candidate_vmul_6 := space_candidate_vmul_6 valid
  candidate_vmul_7 := space_candidate_vmul_7 valid
  candidate_vmul_8 := space_candidate_vmul_8 valid
  candidate_vmul_9 := space_candidate_vmul_9 valid
  candidate_vdiv_1 := space_candidate_vdiv_1 valid
  candidate_vdiv_2 := space_candidate_vdiv_2 valid
  candidate_vneg := space_candidate_vneg valid
  candidate_vmul_10 := space_candidate_vmul_10 valid
  candidate_vdiv_3 := space_candidate_vdiv_3 valid
  candidate_vsum_7 := space_candidate_vsum_7 valid
  candidate_vadd_1 := space_candidate_vadd_1 valid
  candidate_vsigmoid_backward := space_candidate_vsigmoid_backward valid
  candidate_vto_copy_3 := space_candidate_vto_copy_3 valid

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {offset : Nat}
    (outside : interface.Outside vals r offset) :
    ∀ p ∈ writes42, p.OutsideOriginal r offset := by
  intro p included
  simp only [writes0, writes42, writes41, writes40, writes39, writes38, writes37, writes36, writes35, writes34, writes33, writes32, writes31, writes30, writes29, writes28, writes27, writes26, writes25, writes24, writes23, writes22, writes18, writes17, writes16, writes15, writes14, writes13, writes12, writes11, writes10, writes9, writes8, writes7, writes6, writes5, writes4, writes3, writes2, writes1, writes21, normalizationWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine outside_of_lanes (n := 512) r "out" offset ?_
    intro i
    have h : r ≠ "out" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.1 (0 : Fin 1) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vto_copy_3" offset ?_
    intro i
    have h : r ≠ "vto_copy_3" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (40 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vsigmoid_backward" offset ?_
    intro i
    have h : r ≠ "vsigmoid_backward" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (39 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vadd_1" offset ?_
    intro i
    have h : r ≠ "vadd_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (38 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "vsum_6" offset ?_
    intro i
    have h : r ≠ "vsum_6" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (37 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vdiv_3" offset ?_
    intro i
    have h : r ≠ "vdiv_3" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (36 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vmul_9" offset ?_
    intro i
    have h : r ≠ "vmul_9" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (35 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vneg" offset ?_
    intro i
    have h : r ≠ "vneg" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (34 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vdiv_2" offset ?_
    intro i
    have h : r ≠ "vdiv_2" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (33 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vdiv_1" offset ?_
    intro i
    have h : r ≠ "vdiv_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (32 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vmul_8" offset ?_
    intro i
    have h : r ≠ "vmul_8" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (31 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "vmul_7" offset ?_
    intro i
    have h : r ≠ "vmul_7" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (30 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vmul_6" offset ?_
    intro i
    have h : r ≠ "vmul_6" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (29 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vmul_5" offset ?_
    intro i
    have h : r ≠ "vmul_5" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (28 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vmul_4" offset ?_
    intro i
    have h : r ≠ "vmul_4" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (27 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vreciprocal" offset ?_
    intro i
    have h : r ≠ "vreciprocal" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (26 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vmul_3" offset ?_
    intro i
    have h : r ≠ "vmul_3" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (25 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vmul_2" offset ?_
    intro i
    have h : r ≠ "vmul_2" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (24 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vsum_5" offset ?_
    intro i
    have h : r ≠ "vsum_5" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (23 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "vmul_1" offset ?_
    intro i
    have h : r ≠ "vmul_1" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (22 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "vsum_4" offset ?_
    intro i
    have h : r ≠ "vsum_4" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (21 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vclamp_min" offset ?_
    intro i
    have h : r ≠ "vclamp_min" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (20 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vclamp_min" offset ?_
    intro i
    have h : r ≠ "vclamp_min" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (20 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vsum_3" offset ?_
    intro i
    have h : r ≠ "vsum_3" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (18 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vfloor_divide" offset ?_
    intro i
    have h : r ≠ "vfloor_divide" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (19 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vsum_3" offset ?_
    intro i
    have h : r ≠ "vsum_3" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (18 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "vfloor_divide" offset ?_
    intro i
    have h : r ≠ "vfloor_divide" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (19 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "vsum_2" offset ?_
    intro i
    have h : r ≠ "vsum_2" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (17 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vmul" offset ?_
    intro i
    have h : r ≠ "vmul" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (16 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vbitwise_and" offset ?_
    intro i
    have h : r ≠ "vbitwise_and" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (15 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "vbitwise_not" offset ?_
    intro i
    have h : r ≠ "vbitwise_not" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (14 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vto_copy_2" offset ?_
    intro i
    have h : r ≠ "vto_copy_2" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (13 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vscatter" offset ?_
    intro i
    have h : r ≠ "vscatter" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (12 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vto_copy_1" offset ?_
    intro i
    have h : r ≠ "vto_copy_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (11 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vsort_index" offset ?_
    intro i
    have h : r ≠ "vsort_index" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (10 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vsort_value" offset ?_
    intro i
    have h : r ≠ "vsort_value" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (9 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vwhere" offset ?_
    intro i
    have h : r ≠ "vwhere" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (8 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "visnan" offset ?_
    intro i
    have h : r ≠ "visnan" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (7 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vdiv" offset ?_
    intro i
    have h : r ≠ "vdiv" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (6 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "vadd" offset ?_
    intro i
    have h : r ≠ "vadd" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (5 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "vsum_1" offset ?_
    intro i
    have h : r ≠ "vsum_1" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (4 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vsigmoid" offset ?_
    intro i
    have h : r ≠ "vsigmoid" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (3 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "vto_copy" offset ?_
    intro i
    have h : r ≠ "vto_copy" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (2 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "vge" offset ?_
    intro i
    have h : r ≠ "vge" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (1 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "literal_nan" offset ?_
    intro i
    have h : r ≠ "literal_nan" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (0 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {offset : Nat}
    (outside : interface.Outside vals r offset) :
    ∀ p ∈ writes42, p.OutsideCandidate r offset := by
  intro p included
  simp only [writes0, writes42, writes41, writes40, writes39, writes38, writes37, writes36, writes35, writes34, writes33, writes32, writes31, writes30, writes29, writes28, writes27, writes26, writes25, writes24, writes23, writes22, writes18, writes17, writes16, writes15, writes14, writes13, writes12, writes11, writes10, writes9, writes8, writes7, writes6, writes5, writes4, writes3, writes2, writes1, writes21, normalizationWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p
  · refine outside_of_lanes (n := 512) r "out" offset ?_
    intro i
    have h : r ≠ "out" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.1 (0 : Fin 1) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vto_copy_3" offset ?_
    intro i
    have h : r ≠ "candidate_vto_copy_3" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (84 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vsigmoid_backward" offset ?_
    intro i
    have h : r ≠ "candidate_vsigmoid_backward" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (83 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vadd_1" offset ?_
    intro i
    have h : r ≠ "candidate_vadd_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (82 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "candidate_vsum_7" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_7" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (81 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vdiv_3" offset ?_
    intro i
    have h : r ≠ "candidate_vdiv_3" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (80 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vmul_10" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_10" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (79 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vneg" offset ?_
    intro i
    have h : r ≠ "candidate_vneg" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (78 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vdiv_2" offset ?_
    intro i
    have h : r ≠ "candidate_vdiv_2" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (77 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vdiv_1" offset ?_
    intro i
    have h : r ≠ "candidate_vdiv_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (76 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vmul_9" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_9" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (75 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "candidate_vmul_8" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_8" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (74 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vmul_7" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_7" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (73 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vmul_6" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_6" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (72 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vmul_5" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_5" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (71 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vreciprocal" offset ?_
    intro i
    have h : r ≠ "candidate_vreciprocal" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (70 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vmul_4" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_4" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (69 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vmul_3" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_3" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (68 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vsum_6" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_6" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (67 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "candidate_vmul_2" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_2" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (66 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "candidate_vsum_5" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_5" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (65 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vclamp_min" offset ?_
    intro i
    have h : r ≠ "candidate_vclamp_min" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (61 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vclamp_min_1" offset ?_
    intro i
    have h : r ≠ "candidate_vclamp_min_1" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (64 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vsum_3" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_3" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (59 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vfloor_divide" offset ?_
    intro i
    have h : r ≠ "candidate_vfloor_divide" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (60 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vsum_4" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_4" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (62 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_vfloor_divide_1" offset ?_
    intro i
    have h : r ≠ "candidate_vfloor_divide_1" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (63 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 16) r "candidate_vsum_2" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_2" ∨ offset ≠ TileShape.linearIndex [16] (i, PUnit.unit) :=
      outside.2 (58 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vmul_1" offset ?_
    intro i
    have h : r ≠ "candidate_vmul_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (57 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vmul" offset ?_
    intro i
    have h : r ≠ "candidate_vmul" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (56 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "candidate_vbitwise_not" offset ?_
    intro i
    have h : r ≠ "candidate_vbitwise_not" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (55 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vto_copy_2" offset ?_
    intro i
    have h : r ≠ "candidate_vto_copy_2" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (54 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vscatter" offset ?_
    intro i
    have h : r ≠ "candidate_vscatter" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (53 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vto_copy_1" offset ?_
    intro i
    have h : r ≠ "candidate_vto_copy_1" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (52 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vsort_index" offset ?_
    intro i
    have h : r ≠ "candidate_vsort_index" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (51 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vsort_value" offset ?_
    intro i
    have h : r ≠ "candidate_vsort_value" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (50 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vwhere" offset ?_
    intro i
    have h : r ≠ "candidate_vwhere" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (49 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_visnan" offset ?_
    intro i
    have h : r ≠ "candidate_visnan" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (48 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vdiv" offset ?_
    intro i
    have h : r ≠ "candidate_vdiv" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (47 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "candidate_vadd" offset ?_
    intro i
    have h : r ≠ "candidate_vadd" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (46 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "candidate_vsum_1" offset ?_
    intro i
    have h : r ≠ "candidate_vsum_1" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (45 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vsigmoid" offset ?_
    intro i
    have h : r ≠ "candidate_vsigmoid" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (44 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 512) r "candidate_vto_copy" offset ?_
    intro i
    have h : r ≠ "candidate_vto_copy" ∨ offset ≠ TileShape.linearIndex [512] (i, PUnit.unit) :=
      outside.2 (43 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 32) r "candidate_vge" offset ?_
    intro i
    have h : r ≠ "candidate_vge" ∨ offset ≠ TileShape.linearIndex [32] (i, PUnit.unit) :=
      outside.2 (42 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  · refine outside_of_lanes (n := 1) r "candidate_literal_nan" offset ?_
    intro i
    have h : r ≠ "candidate_literal_nan" ∨ offset ≠ TileShape.linearIndex [1] (i, PUnit.unit) :=
      outside.2 (41 : Fin 85) (i, PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h

#axiomsClean all_capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
