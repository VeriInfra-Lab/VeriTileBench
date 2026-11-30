import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.local_fused_hc_head_dfn.IO
import bench.pretrain_kernels.tasks.local_fused_hc_head_dfn.Proofs.FP.Execution

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_fused_hc_head_dfn
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 33000000

abbrev interface := IO.FP.io Word

theorem capacities {bounds : RegionName → Nat} {vals : interface.Inputs}
    (valid : interface.InBounds bounds vals) : Capacities bounds := by
  constructor
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "input0" :=
      valid.2.1 (0 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "input1" :=
      valid.2.1 (1 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit) < bounds "input2" :=
      valid.2.1 (2 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=4)
    intro i
    have h : TileShape.linearIndex [4] (i,PUnit.unit) < bounds "input3" :=
      valid.2.1 (3 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "input4" :=
      valid.2.1 (4 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "out" :=
      valid.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "vto_copy" :=
      valid.2.2.2 (0 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "vpow_1" :=
      valid.2.2.2 (1 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vmean" :=
      valid.2.2.2 (2 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vadd" :=
      valid.2.2.2 (3 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "vrsqrt" :=
      valid.2.2.2 (4 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmm" :=
      valid.2.2.2 (5 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmul" :=
      valid.2.2.2 (6 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmul_1" :=
      valid.2.2.2 (7 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vadd_1" :=
      valid.2.2.2 (8 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vsigmoid" :=
      valid.2.2.2 (9 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "vto_copy_2" :=
      valid.2.2.2 (10 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "vmul_3" :=
      valid.2.2.2 (11 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vsum_2" :=
      valid.2.2.2 (12 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vsigmoid_backward" :=
      valid.2.2.2 (13 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmul_4" :=
      valid.2.2.2 (14 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmul_5" :=
      valid.2.2.2 (15 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmm_1" :=
      valid.2.2.2 (16 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      valid.2.2.2 (17 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "candidate_vpow_1" :=
      valid.2.2.2 (18 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vmean" :=
      valid.2.2.2 (19 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vadd" :=
      valid.2.2.2 (20 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=8192)
    intro i
    have h : TileShape.linearIndex [8192] (i,PUnit.unit) < bounds "candidate_vrsqrt" :=
      valid.2.2.2 (21 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmm" :=
      valid.2.2.2 (22 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmul" :=
      valid.2.2.2 (23 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      valid.2.2.2 (24 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vadd_1" :=
      valid.2.2.2 (25 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vsigmoid" :=
      valid.2.2.2 (26 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=16777216)
    intro i
    have h : TileShape.linearIndex [16777216] (i,PUnit.unit) < bounds "candidate_vto_copy_2" :=
      valid.2.2.2 (27 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=67108864)
    intro i
    have h : TileShape.linearIndex [67108864] (i,PUnit.unit) < bounds "candidate_vmul_3" :=
      valid.2.2.2 (28 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vsum_2" :=
      valid.2.2.2 (29 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vsigmoid_backward" :=
      valid.2.2.2 (30 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmul_4" :=
      valid.2.2.2 (31 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmul_5" :=
      valid.2.2.2 (32 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n:=32768)
    intro i
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmm_1" :=
      valid.2.2.2 (33 : Fin 34) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideOriginal {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes18, p.OutsideOriginal r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=32768) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmm_1" off ?_
    intro j
    have h : r≠"vmm_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (16 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmul_5" off ?_
    intro j
    have h : r≠"vmul_5" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (15 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmul_4" off ?_
    intro j
    have h : r≠"vmul_4" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (14 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vsigmoid_backward" off ?_
    intro j
    have h : r≠"vsigmoid_backward" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (13 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vsum_2" off ?_
    intro j
    have h : r≠"vsum_2" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (12 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "vmul_3" off ?_
    intro j
    have h : r≠"vmul_3" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (11 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16777216) r "vto_copy_2" off ?_
    intro j
    have h : r≠"vto_copy_2" ∨ off≠TileShape.linearIndex [16777216] (j,PUnit.unit) :=
      outside.2 (10 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vsigmoid" off ?_
    intro j
    have h : r≠"vsigmoid" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (9 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vadd_1" off ?_
    intro j
    have h : r≠"vadd_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (8 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmul_1" off ?_
    intro j
    have h : r≠"vmul_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (7 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmul" off ?_
    intro j
    have h : r≠"vmul" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (6 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "vmm" off ?_
    intro j
    have h : r≠"vmm" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (5 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vrsqrt" off ?_
    intro j
    have h : r≠"vrsqrt" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (4 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vadd" off ?_
    intro j
    have h : r≠"vadd" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (3 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "vmean" off ?_
    intro j
    have h : r≠"vmean" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (2 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "vpow_1" off ?_
    intro j
    have h : r≠"vpow_1" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (1 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "vto_copy" off ?_
    intro j
    have h : r≠"vto_copy" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (0 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

theorem outsideCandidate {vals : interface.Inputs} {r : RegionName} {off : Nat}
    (outside : interface.Outside vals r off) :
    ∀ p ∈ writes18, p.OutsideCandidate r off := by
  intro p present
  simp only [writes0, writes1, writes2, writes3, writes4, writes5, writes6, writes7, writes8, writes9, writes10, writes11, writes12, writes13, writes14, writes15, writes16, writes17, writes18, written0, written1, written2, written3, written4, written5, written6, written7, written8, written9, written10, written11, written12, written13, written14, written15, written16, written17,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · refine outside_of_lanes (n:=32768) r "out" off ?_
    intro j
    have h : r≠"out" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmm_1" off ?_
    intro j
    have h : r≠"candidate_vmm_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (33 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmul_5" off ?_
    intro j
    have h : r≠"candidate_vmul_5" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (32 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmul_4" off ?_
    intro j
    have h : r≠"candidate_vmul_4" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (31 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vsigmoid_backward" off ?_
    intro j
    have h : r≠"candidate_vsigmoid_backward" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (30 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vsum_2" off ?_
    intro j
    have h : r≠"candidate_vsum_2" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (29 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "candidate_vmul_3" off ?_
    intro j
    have h : r≠"candidate_vmul_3" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (28 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=16777216) r "candidate_vto_copy_2" off ?_
    intro j
    have h : r≠"candidate_vto_copy_2" ∨ off≠TileShape.linearIndex [16777216] (j,PUnit.unit) :=
      outside.2 (27 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vsigmoid" off ?_
    intro j
    have h : r≠"candidate_vsigmoid" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (26 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vadd_1" off ?_
    intro j
    have h : r≠"candidate_vadd_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (25 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmul_1" off ?_
    intro j
    have h : r≠"candidate_vmul_1" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (24 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmul" off ?_
    intro j
    have h : r≠"candidate_vmul" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (23 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=32768) r "candidate_vmm" off ?_
    intro j
    have h : r≠"candidate_vmm" ∨ off≠TileShape.linearIndex [32768] (j,PUnit.unit) :=
      outside.2 (22 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vrsqrt" off ?_
    intro j
    have h : r≠"candidate_vrsqrt" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (21 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vadd" off ?_
    intro j
    have h : r≠"candidate_vadd" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (20 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=8192) r "candidate_vmean" off ?_
    intro j
    have h : r≠"candidate_vmean" ∨ off≠TileShape.linearIndex [8192] (j,PUnit.unit) :=
      outside.2 (19 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "candidate_vpow_1" off ?_
    intro j
    have h : r≠"candidate_vpow_1" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (18 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · refine outside_of_lanes (n:=67108864) r "candidate_vto_copy" off ?_
    intro j
    have h : r≠"candidate_vto_copy" ∨ off≠TileShape.linearIndex [67108864] (j,PUnit.unit) :=
      outside.2 (17 : Fin 34) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacities
#axiomsClean outsideOriginal
#axiomsClean outsideCandidate
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
