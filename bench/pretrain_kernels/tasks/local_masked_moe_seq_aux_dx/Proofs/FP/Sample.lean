import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.IO
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SigmoidBounds
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import Mathlib.Tactic.IntervalCases

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (lastSigmoid selectedSigmoid sigmoidTable table_lookup)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

def lengths (index : Nat) : Int := ([1, 3, 0, 6] : List Int).getD index 0

def logitsWord (offset : Nat) : FP.Value .bf16 :=
  let row := offset / 16
  let expert := offset % 16
  let words :=
    if row = 29 then [0xc1bf, 0xc080, 0x0000] else [0xc080, 0xc1bf, 0xc1c0]
  FP.Value.ofBits .bf16 (words.getD expert 0xc200)

def witnessSigmoid (offset : Nat) : FP.Value .fp32 :=
  let sigmoids := if offset / 16 = 29 then lastSigmoid else selectedSigmoid
  sigmoids.getD (offset % 16) (FP.Value.ofBits .fp32 0)

theorem logits_fit_sigmoid_table (offset : Nat) :
    ((FP.cast .fp32 .ieeeValue (logitsWord offset)).bits.toNat,
      (witnessSigmoid offset).bits.toNat) ∈ sigmoidTable := by
  simp only [logitsWord, witnessSigmoid]
  have within := Nat.mod_lt offset (by decide : 0 < 16)
  by_cases last : offset / 16 = 29
  all_goals simp only [last, ↓reduceIte]
  all_goals
    generalize offset % 16 = expert at *
    interval_cases expert <;> decide +kernel

/-- Supply the certified sigmoid on the input words occurring in this witness. -/
def withWitnessSigmoid (rest : Algebra Word) : Algebra Word :=
  {rest with unary := fun precision op input =>
    match op with
    | .sigmoid =>
        match sigmoidTable.lookup input.f32.bits.toNat with
        | some word => store32 (FP.Value.ofBits .fp32 word)
        | none => rest.unary precision op input
    | _ => rest.unary precision op input}

theorem witness_sigmoid_eval (rest : Algebra Word) (precision : Option ComputeDType) (offset : Nat) :
    (withWitnessSigmoid rest).unary precision .sigmoid
        (store32 (FP.cast .fp32 .ieeeValue (logitsWord offset))) =
      store32 (witnessSigmoid offset) := by
  have lookup := table_lookup _ _ (logits_fit_sigmoid_table offset)
  have restored :
      FP.Value.ofBits .fp32 (witnessSigmoid offset).bits.toNat = witnessSigmoid offset := by
    cases witnessSigmoid offset
    simp [FP.Value.ofBits, BitVec.ofNat_toNat]
  change (match sigmoidTable.lookup (FP.cast .fp32 .ieeeValue (logitsWord offset)).bits.toNat with
    | some word => store32 (FP.Value.ofBits .fp32 word)
    | none => _) = store32 (witnessSigmoid offset)
  rw [lookup]
  exact congrArg store32 restored

def cells (region : RegionName) (offset : Nat) : Cell Word :=
  if region = "constantf1ebabb642" then Cell.mk .int (lengths offset)
  else if region = "input0" then Cell.mk .bf16 (store16 (logitsWord offset))
  else Cell.mk .bf16 (store16 plus16)

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := cells}

abbrev io := IO.FP.io Word

def inputs : io.Inputs :=
  Fin.cases (fun j => lengths j.1.val)
    (Fin.cases (fun j => store16 (logitsWord j.1.val)) (fun i => Fin.elim0 i))

theorem permitted : IO.FP.admissible inputs := by
  intro j
  rfl

theorem linear_lane {n : Nat} (j : TileIndex [n]) :
    TileShape.linearIndex [n] j = j.1.val := by
  simp only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero]

theorem typed : io.InputCells inputs sample := by
  intro i j _
  fin_cases i
  · change TileIndex [4] at j
    change Cell.mk .int (lengths (TileShape.linearIndex [4] j)) =
      Cell.mk .int (lengths j.1.val)
    rw [linear_lane]
  · change TileIndex [512] at j
    change Cell.mk .bf16 (store16 (logitsWord (TileShape.linearIndex [512] j))) =
      Cell.mk .bf16 (store16 (logitsWord j.1.val))
    rw [linear_lane]

def capacities : List (RegionName × Nat) := [
  (("constantf1ebabb642" : RegionName), 4),
  (("input0" : RegionName), 512),
  (("out" : RegionName), 512),
  (("literal_nan" : RegionName), 1),
  (("vge" : RegionName), 32),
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
  (("vmul" : RegionName), 512),
  (("vsum_2" : RegionName), 64),
  (("vsum_3" : RegionName), 4),
  (("vto_copy_3" : RegionName), 4),
  (("vdiv_1" : RegionName), 4),
  (("vclamp_min" : RegionName), 4),
  (("vreciprocal" : RegionName), 4),
  (("vmul_1" : RegionName), 4),
  (("vpow_1" : RegionName), 4),
  (("vto_copy_4" : RegionName), 4),
  (("vmul_2" : RegionName), 64),
  (("vsum_4" : RegionName), 64),
  (("vmul_3" : RegionName), 64),
  (("vsum_5" : RegionName), 1),
  (("vmul_4" : RegionName), 1),
  (("vdiv_2" : RegionName), 1),
  (("vdiv_3" : RegionName), 1),
  (("vmul_5" : RegionName), 1),
  (("vmul_6" : RegionName), 64),
  (("vmul_7" : RegionName), 512),
  (("vdiv_4" : RegionName), 512),
  (("vdiv_5" : RegionName), 512),
  (("vneg" : RegionName), 512),
  (("vmul_8" : RegionName), 512),
  (("vdiv_6" : RegionName), 512),
  (("vsum_6" : RegionName), 32),
  (("vadd_1" : RegionName), 512),
  (("vsigmoid_backward" : RegionName), 512),
  (("vto_copy_5" : RegionName), 512),
  (("candidate_literal_nan" : RegionName), 1),
  (("candidate_vge" : RegionName), 32),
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
  (("candidate_vmul_1" : RegionName), 512),
  (("candidate_vsum_2" : RegionName), 64),
  (("candidate_vsum_3" : RegionName), 64),
  (("candidate_vsum_4" : RegionName), 4),
  (("candidate_vfloor_divide" : RegionName), 4),
  (("candidate_vclamp_min" : RegionName), 4),
  (("candidate_vmul_2" : RegionName), 64),
  (("candidate_vsum_5" : RegionName), 4),
  (("candidate_vpow_1" : RegionName), 4),
  (("candidate_vmul_3" : RegionName), 4),
  (("candidate_vdiv_1" : RegionName), 4),
  (("candidate_vmean" : RegionName), 1),
  (("candidate_vmul_4" : RegionName), 1),
  (("candidate_vmul_5" : RegionName), 1),
  (("candidate_vdiv_2" : RegionName), 4),
  (("candidate_vdiv_3" : RegionName), 4),
  (("candidate_vmul_6" : RegionName), 64),
  (("candidate_vmul_7" : RegionName), 512),
  (("candidate_vdiv_4" : RegionName), 512),
  (("candidate_vdiv_5" : RegionName), 512),
  (("candidate_vneg" : RegionName), 512),
  (("candidate_vmul_8" : RegionName), 512),
  (("candidate_vdiv_6" : RegionName), 512),
  (("candidate_vsum_6" : RegionName), 32),
  (("candidate_vadd_1" : RegionName), 512),
  (("candidate_vsigmoid_backward" : RegionName), 512),
  (("candidate_vto_copy_3" : RegionName), 512)
]

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (capacities.lookup r).getD 0 else 0

theorem bounded_channel (c : IOChannel) (h : c.shape = [bounds c.buf]) :
    ∀ j : TileIndex c.shape, TileShape.linearIndex c.shape j < bounds c.buf := by
  rw [h]
  intro j
  rw [linear_lane]
  exact j.1.isLt

theorem scratch_shapes :
    io.scratch.all (fun p => decide (p.shape = [bounds p.buf])) = Bool.true := by
  decide +kernel

theorem bounded : io.InBounds bounds inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    fin_cases i
    all_goals exact bounded_channel _ (by decide +kernel) j
  · intro o j _
    fin_cases o
    exact bounded_channel _ (by decide +kernel) j
  · intro k j _
    let channel := io.scratch[k]
    have present : channel ∈ io.scratch := List.getElem_mem k.isLt
    have shaped : channel.shape = [bounds channel.buf] :=
      of_decide_eq_true (List.all_eq_true.mp scratch_shapes channel present)
    exact bounded_channel channel shaped j

#axiomsClean permitted
#axiomsClean typed
#axiomsClean bounded
#axiomsClean logits_fit_sigmoid_table
#axiomsClean witness_sigmoid_eval

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward
