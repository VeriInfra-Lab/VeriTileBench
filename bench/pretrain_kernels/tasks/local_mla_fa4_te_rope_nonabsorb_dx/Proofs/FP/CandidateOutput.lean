import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateOutput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_dx.OutputStoreTrace
open local_mla_fa4_hd256_absorb_dx.OutputStoreWords (store_word)
open RotaryMachine (machine bf16_add)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false

private abbrev body := Kernels.candidate.surfaceBody.drop 848
private abbrev limits := BufferBounds.bounds

private def names : Renaming :=
  ⟨(Equiv.swap ("r125_z" : RegName) "r164_z").trans (Equiv.swap "r125_value" "r164_value"),
    (Equiv.swap ("vmm_7" : RegionName) "candidate_vmm_5").trans
      ((Equiv.swap ("vmm_9" : RegionName) "candidate_vmm_7").trans (Equiv.swap ("vadd_15" : RegionName) "candidate_vadd_18"))⟩

private theorem source : ProgramCorrespondence names
    ((sumCode size).surfaceBody ++ (storeCode size).surfaceBody) body := by
  prove_reduction_correspondence

private theorem sum_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (left : s.mem "vmm_7" 0 = bf plus16) (right : s.mem "vmm_9" 0 = bf plus16) :
    (evaluateSum (machine rest) rows s).val.mem "vadd_15" 0 = bf plus16 := by
  simp only [evaluateSum]
  rw [dense_at rows "vadd_15" _ _ 0 live]
  have address : 0 / 65536 % 2 * 65536 + 0 / 512 % 128 * 512 + 0 % 512 = 0 := by decide +kernel
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk, address]
  rw [left, right, read_bf, bf16_add]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    (store16 (FP.add .ieeeValue plus16 plus16))) = _
  rw [show FP.add .ieeeValue plus16 plus16 = plus16 by decide +kernel]
  rfl

private theorem left_input (s : State Word) :
    (relabel names.symm s).mem "vmm_7" 0 = s.mem "candidate_vmm_5" 0 := rfl

private theorem right_input (s : State Word) :
    (relabel names.symm s).mem "vmm_9" 0 = s.mem "candidate_vmm_7" 0 := rfl

private theorem out_result (s : State Word) :
    (relabel names s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.candidate evaluateSum evaluateStore in
theorem execute (rest : Algebra Word) (s : State Word)
    (key : s.mem "candidate_vmm_5" 0 = bf plus16) (query : s.mem "candidate_vmm_7" 0 = bf plus16) :
    ∃ t, Trace (machine rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  let start := relabel names.symm s
  let done := part (machine rest) (sourceBounds names limits) start
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have zero := sum_zero rest size start (by decide) ((left_input s).trans key) ((right_input s).trans query)
  have word := store_word (machine rest) size _ (by decide) plus16 zero
  exact ⟨relabel names done.val,
    source.transfer_trace (machine rest) limits s done.val done.property.ran done.property.safe,
    (out_result done.val).trans word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateOutput
