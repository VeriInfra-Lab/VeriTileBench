import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.IO
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleWords
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CounterexampleInputs

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open CounterexampleWords

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

abbrev interface := IO.FP.io Word
abbrev model := VeriTile.Triton.FP.MaskedSeqAuxBackward.model

def lengthOf (group : Bool) (index : Nat) : Int := (lengths group).getD index 0

def inputWord (i : Nat) : Word :=
  store16 (FP.Value.ofBits .bf16 (logitWord (i / 16) (i % 16)))

def cells (region : RegionName) (i : Nat) : Cell Word :=
  if region = "constantf1ebabb642" then Cell.mk .int (lengthOf Bool.false i)
  else if region = "constant0d12534efc" then Cell.mk .int (lengthOf Bool.true i)
  else if region = "input0" then Cell.mk .bf16 (inputWord i)
  else Cell.mk .bf16 (store16 plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := cells}

def inputs : interface.Inputs :=
  Fin.cases (fun i => lengthOf Bool.false i.1.val)
    (Fin.cases (fun i => lengthOf Bool.true i.1.val)
      (Fin.cases (fun i => inputWord i.1.val) (fun i => Fin.elim0 i)))

theorem admissible : IO.FP.admissible inputs := by
  constructor <;> intro i <;> fin_cases i <;> rfl

theorem linear_lane {n : Nat} (i : TileIndex [n]) :
    TileShape.linearIndex [n] i = i.1.val := by
  simp only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero]

theorem input_cells : interface.InputCells inputs sample := by
  intro channel i _
  fin_cases channel
  · change TileIndex [4] at i
    change Cell.mk .int (lengthOf Bool.false (TileShape.linearIndex [4] i)) =
      Cell.mk .int (lengthOf Bool.false i.1.val)
    rw [linear_lane]
  · change TileIndex [4] at i
    change Cell.mk .int (lengthOf Bool.true (TileShape.linearIndex [4] i)) =
      Cell.mk .int (lengthOf Bool.true i.1.val)
    rw [linear_lane]
  · change TileIndex [512] at i
    change Cell.mk .bf16 (inputWord (TileShape.linearIndex [512] i)) = Cell.mk .bf16 (inputWord i.1.val)
    rw [linear_lane]

def capacities : List (RegionName × Nat) := [
  (("constantf1ebabb642" : RegionName), 4),
  (("constant0d12534efc" : RegionName), 4),
  (("input0" : RegionName), 512),
  (("out" : RegionName), 512),
  (("literal_nan0" : RegionName), 1),
  (("literal_nan1" : RegionName), 1),
  (("vge" : RegionName), 32),
  (("vge_1" : RegionName), 32),
  (("vto_copy" : RegionName), 512),
  (("vsigmoid" : RegionName), 512),
  (("vsum_1" : RegionName), 32),
  (("vadd" : RegionName), 32),
  (("vdiv" : RegionName), 512),
  (("visnan" : RegionName), 512),
  (("vwhere" : RegionName), 512),
  (("vsort_value" : RegionName), 512),
  (("vsort_index" : RegionName), 512),
  (("vto_copy_1" : RegionName), 512),
  (("vscatter" : RegionName), 512),
  (("vto_copy_2" : RegionName), 512),
  (("vbitwise_not" : RegionName), 32),
  (("vbitwise_and" : RegionName), 512),
  (("vsum_2" : RegionName), 16),
  (("vto_copy_3" : RegionName), 512),
  (("vsigmoid_1" : RegionName), 512),
  (("vsum_7" : RegionName), 32),
  (("vadd_1" : RegionName), 32),
  (("vdiv_3" : RegionName), 512),
  (("visnan_1" : RegionName), 512),
  (("vwhere_1" : RegionName), 512),
  (("vsort_1_value" : RegionName), 512),
  (("vsort_1_index" : RegionName), 512),
  (("vto_copy_4" : RegionName), 512),
  (("vscatter_1" : RegionName), 512),
  (("vto_copy_5" : RegionName), 512),
  (("vbitwise_not_1" : RegionName), 32),
  (("vbitwise_and_1" : RegionName), 512),
  (("vmul_8" : RegionName), 512),
  (("vsum_8" : RegionName), 16),
  (("vsum_9" : RegionName), 1),
  (("vfloor_divide_2" : RegionName), 1),
  (("vadd_2" : RegionName), 16),
  (("vsum_10" : RegionName), 1),
  (("vfloor_divide_3" : RegionName), 1),
  (("vmul_9" : RegionName), 1),
  (("vclamp_min_2" : RegionName), 1),
  (("vdiv_4" : RegionName), 1),
  (("vdiv_5" : RegionName), 16),
  (("vmul_10" : RegionName), 16),
  (("vclamp_min_3" : RegionName), 1),
  (("vsum_11" : RegionName), 16),
  (("vmul_11" : RegionName), 16),
  (("vsum_12" : RegionName), 1),
  (("vmul_12" : RegionName), 1),
  (("vmul_13" : RegionName), 1),
  (("vreciprocal_1" : RegionName), 1),
  (("vmul_14" : RegionName), 1),
  (("vmul_15" : RegionName), 1),
  (("vmul_16" : RegionName), 1),
  (("vmul_17" : RegionName), 16),
  (("vmul_18" : RegionName), 512),
  (("vdiv_6" : RegionName), 512),
  (("vdiv_7" : RegionName), 512),
  (("vneg" : RegionName), 512),
  (("vmul_19" : RegionName), 512),
  (("vdiv_8" : RegionName), 512),
  (("vsum_13" : RegionName), 32),
  (("vadd_3" : RegionName), 512),
  (("vsigmoid_backward" : RegionName), 512),
  (("vto_copy_6" : RegionName), 512),
  (("candidate_literal_nan0" : RegionName), 1),
  (("candidate_literal_nan1" : RegionName), 1),
  (("candidate_vge" : RegionName), 32),
  (("candidate_vge_1" : RegionName), 32),
  (("candidate_vto_copy" : RegionName), 512),
  (("candidate_vsigmoid" : RegionName), 512),
  (("candidate_vsum_1" : RegionName), 32),
  (("candidate_vadd" : RegionName), 32),
  (("candidate_vdiv" : RegionName), 512),
  (("candidate_visnan" : RegionName), 512),
  (("candidate_vwhere" : RegionName), 512),
  (("candidate_vsort_value" : RegionName), 512),
  (("candidate_vsort_index" : RegionName), 512),
  (("candidate_vto_copy_1" : RegionName), 512),
  (("candidate_vscatter" : RegionName), 512),
  (("candidate_vto_copy_2" : RegionName), 512),
  (("candidate_vbitwise_not" : RegionName), 32),
  (("candidate_vmul" : RegionName), 512),
  (("candidate_vsum_2" : RegionName), 16),
  (("candidate_vto_copy_3" : RegionName), 512),
  (("candidate_vsigmoid_1" : RegionName), 512),
  (("candidate_vsum_7" : RegionName), 32),
  (("candidate_vadd_1" : RegionName), 32),
  (("candidate_vdiv_1" : RegionName), 512),
  (("candidate_visnan_1" : RegionName), 512),
  (("candidate_vwhere_1" : RegionName), 512),
  (("candidate_vsort_1_value" : RegionName), 512),
  (("candidate_vsort_1_index" : RegionName), 512),
  (("candidate_vto_copy_4" : RegionName), 512),
  (("candidate_vscatter_1" : RegionName), 512),
  (("candidate_vto_copy_5" : RegionName), 512),
  (("candidate_vbitwise_not_1" : RegionName), 32),
  (("candidate_vmul_7" : RegionName), 512),
  (("candidate_vmul_8" : RegionName), 512),
  (("candidate_vsum_8" : RegionName), 16),
  (("candidate_vsum_9" : RegionName), 1),
  (("candidate_vfloor_divide_2" : RegionName), 1),
  (("candidate_vclamp_min_2" : RegionName), 1),
  (("candidate_vadd_2" : RegionName), 16),
  (("candidate_vsum_10" : RegionName), 1),
  (("candidate_vfloor_divide_3" : RegionName), 1),
  (("candidate_vclamp_min_3" : RegionName), 1),
  (("candidate_vsum_11" : RegionName), 16),
  (("candidate_vmul_9" : RegionName), 16),
  (("candidate_vsum_12" : RegionName), 1),
  (("candidate_vmul_10" : RegionName), 1),
  (("candidate_vmul_11" : RegionName), 1),
  (("candidate_vreciprocal_1" : RegionName), 1),
  (("candidate_vmul_12" : RegionName), 1),
  (("candidate_vmul_13" : RegionName), 1),
  (("candidate_vmul_14" : RegionName), 1),
  (("candidate_vmul_15" : RegionName), 16),
  (("candidate_vmul_16" : RegionName), 512),
  (("candidate_vdiv_2" : RegionName), 512),
  (("candidate_vdiv_3" : RegionName), 512),
  (("candidate_vneg" : RegionName), 512),
  (("candidate_vmul_17" : RegionName), 512),
  (("candidate_vdiv_4" : RegionName), 512),
  (("candidate_vsum_13" : RegionName), 32),
  (("candidate_vadd_3" : RegionName), 512),
  (("candidate_vsigmoid_backward" : RegionName), 512),
  (("candidate_vto_copy_6" : RegionName), 512)]

def bounds (r : RegionName) : Nat :=
  if r ∈ interface.buffers then (capacities.lookup r).getD 0 else 0

private theorem bounds_by_shape (c : IOChannel) (shape : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [shape]
  intro j
  rw [linear_lane]
  exact j.1.isLt

theorem scratch_shapes :
    interface.scratch.all (fun c => decide (c.shape = [bounds c.buf])) = Bool.true := by
  decide +kernel

theorem in_bounds : interface.InBounds bounds inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r outside
    exact if_neg outside
  · intro k j _
    fin_cases k
    all_goals exact bounds_by_shape _ (by decide +kernel) j
  · intro k j _
    fin_cases k
    exact bounds_by_shape _ (by decide +kernel) j
  · intro k j _
    let channel := interface.scratch[k]
    have present : channel ∈ interface.scratch := List.getElem_mem k.isLt
    have shape : channel.shape = [bounds channel.buf] :=
      of_decide_eq_true (List.all_eq_true.mp scratch_shapes channel present)
    exact bounds_by_shape channel shape j

#axiomsClean admissible
#axiomsClean input_cells
#axiomsClean scratch_shapes
#axiomsClean in_bounds

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CounterexampleInputs
