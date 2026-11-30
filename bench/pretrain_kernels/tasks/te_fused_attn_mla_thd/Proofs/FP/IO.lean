import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.IO
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Execution

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd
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
      valid.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=98304)
    intro i
    have h : TileShape.linearIndex [98304] (i,PUnit.unit) < bounds "input1" :=
      valid.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "input2" :=
      valid.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "vfill_8" :=
      valid.2.2.2 (0 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_8" :=
      valid.2.2.2 (1 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "vfill_9" :=
      valid.2.2.2 (2 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_9" :=
      valid.2.2.2 (3 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "vfill_10" :=
      valid.2.2.2 (4 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_10" :=
      valid.2.2.2 (5 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "vfill_11" :=
      valid.2.2.2 (6 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "vslice_scatter_11" :=
      valid.2.2.2 (7 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "veq_2" :=
      valid.2.2.2 (8 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vge_2" :=
      valid.2.2.2 (9 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vbitwise_and_2" :=
      valid.2.2.2 (10 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vbitwise_not_2" :=
      valid.2.2.2 (11 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "vmasked_fill_2" :=
      valid.2.2.2 (12 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm_4" :=
      valid.2.2.2 (13 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vmul_2" :=
      valid.2.2.2 (14 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vadd_2" :=
      valid.2.2.2 (15 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_4" :=
      valid.2.2.2 (16 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vsoftmax_2" :=
      valid.2.2.2 (17 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vto_copy_5" :=
      valid.2.2.2 (18 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "vbmm_5" :=
      valid.2.2.2 (19 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "candidate_vfill_8" :=
      valid.2.2.2 (20 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_8" :=
      valid.2.2.2 (21 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "candidate_vfill_9" :=
      valid.2.2.2 (22 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_9" :=
      valid.2.2.2 (23 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=27)
    intro i
    have h : TileShape.linearIndex [27] (i,PUnit.unit) < bounds "candidate_vfill_10" :=
      valid.2.2.2 (24 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_10" :=
      valid.2.2.2 (25 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=37)
    intro i
    have h : TileShape.linearIndex [37] (i,PUnit.unit) < bounds "candidate_vfill_11" :=
      valid.2.2.2 (26 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=128)
    intro i
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "candidate_vslice_scatter_11" :=
      valid.2.2.2 (27 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_veq_2" :=
      valid.2.2.2 (28 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vge_2" :=
      valid.2.2.2 (29 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vbitwise_and_2" :=
      valid.2.2.2 (30 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vbitwise_not_2" :=
      valid.2.2.2 (31 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit) < bounds "candidate_vmasked_fill_2" :=
      valid.2.2.2 (32 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm_4" :=
      valid.2.2.2 (33 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vmul_2" :=
      valid.2.2.2 (34 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vadd_2" :=
      valid.2.2.2 (35 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_4" :=
      valid.2.2.2 (36 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vsoftmax_2" :=
      valid.2.2.2 (37 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vto_copy_5" :=
      valid.2.2.2 (38 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=65536)
    intro i
    have h : TileShape.linearIndex [65536] (i,PUnit.unit) < bounds "candidate_vbmm_5" :=
      valid.2.2.2 (39 : Fin 40) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes21, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=65536) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm_5" off ?_
    intro j
    have h : r≠"vbmm_5" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (19 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_5" off ?_
    intro j
    have h : r≠"vto_copy_5" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (18 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vsoftmax_2" off ?_
    intro j
    have h : r≠"vsoftmax_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (17 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vto_copy_4" off ?_
    intro j
    have h : r≠"vto_copy_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (16 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vadd_2" off ?_
    intro j
    have h : r≠"vadd_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (15 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vmul_2" off ?_
    intro j
    have h : r≠"vmul_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (14 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "vbmm_4" off ?_
    intro j
    have h : r≠"vbmm_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (13 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vmasked_fill_2" off ?_
    intro j
    have h : r≠"vmasked_fill_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (12 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vbitwise_not_2" off ?_
    intro j
    have h : r≠"vbitwise_not_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (11 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vbitwise_and_2" off ?_
    intro j
    have h : r≠"vbitwise_and_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (10 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "vge_2" off ?_
    intro j
    have h : r≠"vge_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (9 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "veq_2" off ?_
    intro j
    have h : r≠"veq_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (8 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_11" off ?_
    intro j
    have h : r≠"vslice_scatter_11" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (7 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "vfill_11" off ?_
    intro j
    have h : r≠"vfill_11" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (6 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_10" off ?_
    intro j
    have h : r≠"vslice_scatter_10" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (5 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "vfill_10" off ?_
    intro j
    have h : r≠"vfill_10" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (4 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_9" off ?_
    intro j
    have h : r≠"vslice_scatter_9" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (3 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "vfill_9" off ?_
    intro j
    have h : r≠"vfill_9" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (2 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "vslice_scatter_8" off ?_
    intro j
    have h : r≠"vslice_scatter_8" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (1 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "vfill_8" off ?_
    intro j
    have h : r≠"vfill_8" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (0 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes21, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, writes19, writes20, writes21, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17, written18, written19, written20,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=65536) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm_5" off ?_
    intro j
    have h : r≠"candidate_vbmm_5" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (39 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_5" off ?_
    intro j
    have h : r≠"candidate_vto_copy_5" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (38 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vsoftmax_2" off ?_
    intro j
    have h : r≠"candidate_vsoftmax_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (37 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vto_copy_4" off ?_
    intro j
    have h : r≠"candidate_vto_copy_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (36 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vadd_2" off ?_
    intro j
    have h : r≠"candidate_vadd_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (35 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vmul_2" off ?_
    intro j
    have h : r≠"candidate_vmul_2" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (34 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=65536) r "candidate_vbmm_4" off ?_
    intro j
    have h : r≠"candidate_vbmm_4" ∨ off≠TileShape.linearIndex [65536] (j,PUnit.unit) :=
      outside.2 (33 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vmasked_fill_2" off ?_
    intro j
    have h : r≠"candidate_vmasked_fill_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (32 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vbitwise_not_2" off ?_
    intro j
    have h : r≠"candidate_vbitwise_not_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (31 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vbitwise_and_2" off ?_
    intro j
    have h : r≠"candidate_vbitwise_and_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (30 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_vge_2" off ?_
    intro j
    have h : r≠"candidate_vge_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (29 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16384) r "candidate_veq_2" off ?_
    intro j
    have h : r≠"candidate_veq_2" ∨ off≠TileShape.linearIndex [16384] (j,PUnit.unit) :=
      outside.2 (28 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_11" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_11" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (27 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "candidate_vfill_11" off ?_
    intro j
    have h : r≠"candidate_vfill_11" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (26 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_10" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_10" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (25 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "candidate_vfill_10" off ?_
    intro j
    have h : r≠"candidate_vfill_10" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (24 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_9" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_9" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (23 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=27) r "candidate_vfill_9" off ?_
    intro j
    have h : r≠"candidate_vfill_9" ∨ off≠TileShape.linearIndex [27] (j,PUnit.unit) :=
      outside.2 (22 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=128) r "candidate_vslice_scatter_8" off ?_
    intro j
    have h : r≠"candidate_vslice_scatter_8" ∨ off≠TileShape.linearIndex [128] (j,PUnit.unit) :=
      outside.2 (21 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=37) r "candidate_vfill_8" off ?_
    intro j
    have h : r≠"candidate_vfill_8" ∨ off≠TileShape.linearIndex [37] (j,PUnit.unit) :=
      outside.2 (20 : Fin 40) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
