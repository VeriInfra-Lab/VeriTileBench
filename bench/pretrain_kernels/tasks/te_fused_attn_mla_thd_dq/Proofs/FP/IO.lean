import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.IO
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Execution

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd_dq
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 33000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : Capacities bounds := by
  constructor
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "input0" :=
      valid.2.1 (0 : Fin 4) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "input1" :=
      valid.2.1 (1 : Fin 4) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "input2" :=
      valid.2.1 (2 : Fin 4) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "input3" :=
      valid.2.1 (3 : Fin 4) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "vfill" :=
      valid.2.2.2 (0 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter" :=
      valid.2.2.2 (1 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "vfill_1" :=
      valid.2.2.2 (2 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_1" :=
      valid.2.2.2 (3 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "vfill_2" :=
      valid.2.2.2 (4 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_2" :=
      valid.2.2.2 (5 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "vfill_3" :=
      valid.2.2.2 (6 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_3" :=
      valid.2.2.2 (7 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "veq" :=
      valid.2.2.2 (8 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vge" :=
      valid.2.2.2 (9 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vbitwise_and" :=
      valid.2.2.2 (10 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vbitwise_not" :=
      valid.2.2.2 (11 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vmasked_fill" :=
      valid.2.2.2 (12 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm" :=
      valid.2.2.2 (13 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (14 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd" :=
      valid.2.2.2 (15 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (16 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsoftmax" :=
      valid.2.2.2 (17 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm_2" :=
      valid.2.2.2 (18 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (19 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsoftmax_backward_data" :=
      valid.2.2.2 (20 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_3" :=
      valid.2.2.2 (21 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_1" :=
      valid.2.2.2 (22 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "vbmm_3" :=
      valid.2.2.2 (23 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "candidate_vfill" :=
      valid.2.2.2 (24 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter" :=
      valid.2.2.2 (25 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "candidate_vfill_1" :=
      valid.2.2.2 (26 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_1" :=
      valid.2.2.2 (27 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "candidate_vfill_2" :=
      valid.2.2.2 (28 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_2" :=
      valid.2.2.2 (29 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "candidate_vfill_3" :=
      valid.2.2.2 (30 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_3" :=
      valid.2.2.2 (31 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_veq" :=
      valid.2.2.2 (32 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vge" :=
      valid.2.2.2 (33 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vbitwise_and" :=
      valid.2.2.2 (34 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vbitwise_not" :=
      valid.2.2.2 (35 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vmasked_fill" :=
      valid.2.2.2 (36 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm" :=
      valid.2.2.2 (37 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (38 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd" :=
      valid.2.2.2 (39 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (40 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsoftmax" :=
      valid.2.2.2 (41 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm_2" :=
      valid.2.2.2 (42 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (43 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsoftmax_backward_data" :=
      valid.2.2.2 (44 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      valid.2.2.2 (45 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (46 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "candidate_vbmm_3" :=
      valid.2.2.2 (47 : Fin 48) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes25, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=98304) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [98304] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=98304) r "vbmm_3" off ?_
    intro j
    have h : r≠"vbmm_3" ∨ off≠TileShape.linearIndex [98304] (j,PUnit.unit) :=
      outside.2 (23 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_1" off ?_
    intro j
    have h : r≠"vmul_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (22 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_3" off ?_
    intro j
    have h : r≠"vto_copy_3" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (21 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsoftmax_backward_data" off ?_
    intro j
    have h : r≠"vsoftmax_backward_data" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (20 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_2" off ?_
    intro j
    have h : r≠"vto_copy_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (19 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm_2" off ?_
    intro j
    have h : r≠"vbmm_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsoftmax" off ?_
    intro j
    have h : r≠"vsoftmax" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (17 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy" off ?_
    intro j
    have h : r≠"vto_copy" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (16 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd" off ?_
    intro j
    have h : r≠"vadd" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (15 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul" off ?_
    intro j
    have h : r≠"vmul" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (14 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm" off ?_
    intro j
    have h : r≠"vbmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (13 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vmasked_fill" off ?_
    intro j
    have h : r≠"vmasked_fill" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (12 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vbitwise_not" off ?_
    intro j
    have h : r≠"vbitwise_not" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (11 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vbitwise_and" off ?_
    intro j
    have h : r≠"vbitwise_and" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (10 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vge" off ?_
    intro j
    have h : r≠"vge" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (9 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "veq" off ?_
    intro j
    have h : r≠"veq" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (8 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_3" off ?_
    intro j
    have h : r≠"vslice_scatter_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (7 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "vfill_3" off ?_
    intro j
    have h : r≠"vfill_3" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (6 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_2" off ?_
    intro j
    have h : r≠"vslice_scatter_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (5 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "vfill_2" off ?_
    intro j
    have h : r≠"vfill_2" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (4 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_1" off ?_
    intro j
    have h : r≠"vslice_scatter_1" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (3 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "vfill_1" off ?_
    intro j
    have h : r≠"vfill_1" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (2 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter" off ?_
    intro j
    have h : r≠"vslice_scatter" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (1 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "vfill" off ?_
    intro j
    have h : r≠"vfill" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (0 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes25, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, writes22, writes23, writes24, writes25, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20, written21, written22, written23, written24,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=98304) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [98304] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=98304) r "candidate_vbmm_3" off ?_
    intro j
    have h : r≠"candidate_vbmm_3" ∨ off≠TileShape.linearIndex [98304] (j,PUnit.unit) :=
      outside.2 (47 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_1" off ?_
    intro j
    have h : r≠"candidate_vmul_1" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (46 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_3" off ?_
    intro j
    have h : r≠"candidate_vto_copy_3" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (45 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsoftmax_backward_data" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_backward_data" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (44 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_2" off ?_
    intro j
    have h : r≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (43 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm_2" off ?_
    intro j
    have h : r≠"candidate_vbmm_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (42 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsoftmax" off ?_
    intro j
    have h : r≠"candidate_vsoftmax" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (41 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy" off ?_
    intro j
    have h : r≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (40 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd" off ?_
    intro j
    have h : r≠"candidate_vadd" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (39 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul" off ?_
    intro j
    have h : r≠"candidate_vmul" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (38 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm" off ?_
    intro j
    have h : r≠"candidate_vbmm" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (37 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vmasked_fill" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (36 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vbitwise_not" off ?_
    intro j
    have h : r≠"candidate_vbitwise_not" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (35 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vbitwise_and" off ?_
    intro j
    have h : r≠"candidate_vbitwise_and" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (34 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vge" off ?_
    intro j
    have h : r≠"candidate_vge" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (33 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_veq" off ?_
    intro j
    have h : r≠"candidate_veq" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (32 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_3" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_3" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (31 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "candidate_vfill_3" off ?_
    intro j
    have h : r≠"candidate_vfill_3" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (30 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_2" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_2" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (29 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "candidate_vfill_2" off ?_
    intro j
    have h : r≠"candidate_vfill_2" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (28 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_1" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_1" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (27 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "candidate_vfill_1" off ?_
    intro j
    have h : r≠"candidate_vfill_1" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (26 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (25 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "candidate_vfill" off ?_
    intro j
    have h : r≠"candidate_vfill" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (24 : Fin 48) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
