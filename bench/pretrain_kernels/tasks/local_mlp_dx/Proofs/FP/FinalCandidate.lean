import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Observation
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.GradientCandidate
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.FinalWords
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell14
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarCandidate4

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 13800000
set_option linter.unusedSimpArgs false

private theorem packed_value (a : Carrier) : (Cell.mk .bf16 a).read .bf16=a := by simp [Cell.read]
private theorem packed_cast (rest : Algebra Carrier) (a : Carrier) :
    (profile (witnessRest rest)).cast none .bf16 .bf16 a=a := rfl

theorem packed_gradient_cell (rest : Algebra Carrier) (n : Nat) (s : State Carrier) (i : Fin 12288)
    (inBounds : i.val<n) :
    ((execCandidate15 (witnessRest rest) n s).val.mem "candidate_vcat_1" i.val).read .bf16 =
      if i.val<6144 then (s.mem "candidate_vto_copy_5" i.val).read .bf16
      else (s.mem "candidate_vto_copy_4" (i.val-6144)).read .bf16 := by
  have hi:=i.isLt
  have head : i.val/1572864=0 := Nat.div_eq_of_lt (by omega)
  have row : i.val/12288=0 := Nat.div_eq_of_lt hi
  simp only [execCandidate15]
  rw [PointwiseScratch.dense_at n "candidate_vcat_1" _ _ _ inBounds]
  simp only [packed_value,packed_cast,ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,
    Nat.mod_eq_of_lt hi,head,row,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.sub_zero]
  by_cases half : i.val<6144
  · simp only [half,if_true,Nat.mod_eq_of_lt half]
  · have remain : i.val-6144<6144 := by omega
    simp only [half,if_false,Nat.mod_eq_of_lt remain]

attribute [local irreducible] execCandidate15 in
theorem witnessPackedGradient (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Fin 12288) :
    (t.s15.mem "candidate_vcat_1" i.val).read .bf16=value16 (packedBackwardInput i) := by
  have hi:=i.isLt
  have stored := packed_gradient_cell rest 3145728 t.s14 i (by omega)
  have eq := Option.some.inj (t.r15.symm.trans (execCandidate15 (witnessRest rest) 3145728 t.s14).property)
  have read := (congrArg (fun x : State Carrier=>(x.mem "candidate_vcat_1" i.val).read .bf16) eq).trans stored
  by_cases h : i.val<6144
  · rw [if_pos h] at read
    simpa only [packedBackwardInput,h,if_true,backwardInput] using
      read.trans (gradientCandidate14 rest t (⟨i.val,h⟩ : Fin 6144))
  · rw [if_neg h] at read
    let gap : Fin 6144 := ⟨i.val-6144,by omega⟩
    have middle : (t.s14.mem "candidate_vto_copy_4" gap.val).read .bf16=
        value16 (sampleWord positiveGate gap.val) := by
      rw [frameRunCandidate14 (witnessRest rest) t.s13 t.s14 t.r14 "candidate_vto_copy_4" gap.val (Or.inl (by decide)),
          frameRunCandidate13 (witnessRest rest) t.s12 t.s13 t.r13 "candidate_vto_copy_4" gap.val (Or.inl (by decide))]
      exact gradientCandidate12 rest t gap
    simpa only [packedBackwardInput,h,if_false,backwardInput] using read.trans middle

attribute [local irreducible] execCandidate16 in
theorem endingCandidate16 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState) :
    (t.s16.mem "candidate_vmm_3" 1).read .bf16=value16 newWord := by
  have left (i : Fin 12288) :
      inputACandidate16 256 t.s15 (0,i,PUnit.unit)=value16 (packedBackwardInput i) := by
    have hi:=i.isLt
    have head : i.val/1572864=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputACandidate16,Fin.val_zero,Nat.zero_mul,Nat.zero_add,head,Nat.zero_mod,
      Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
    exact witnessPackedGradient rest t i
  have right (i : Fin 12288) :
      inputBCandidate16 t.s15 (i,1,PUnit.unit)=value16 (packedBackwardWeight i) := by
    have hi:=i.isLt
    have one : (1 : Fin 2048).val%2048=1 := by decide
    simp only [inputBCandidate16,Nat.mod_eq_of_lt hi,one]
    rw [frameRunCandidate15 (witnessRest rest) t.s14 t.s15 t.r15
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate14 (witnessRest rest) t.s13 t.s14 t.r14
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate13 (witnessRest rest) t.s12 t.s13 t.r13
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate12 (witnessRest rest) t.s11 t.s12 t.r12
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate11 (witnessRest rest) t.s10 t.s11 t.r11
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate10 (witnessRest rest) t.s9 t.s10 t.r10
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate9 (witnessRest rest) t.s8 t.s9 t.r9
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate8 (witnessRest rest) t.s7 t.s8 t.r8
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate7 (witnessRest rest) t.s6 t.s7 t.r7
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate6 (witnessRest rest) t.s5 t.s6 t.r6
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate5 (witnessRest rest) t.s4 t.s5 t.r5
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunCandidate4 (witnessRest rest) t.s3 t.s4 t.r4
      "candidate_vcat" (i.val*2048+1) (Or.inl (by decide))]
    have read := witnessPackedWeight rest t i (1 : Fin 2048)
    by_cases half : i.val<6144 <;>
      simpa only [packedBackwardWeight,backwardWeight,half,if_true,if_false,Bool.false_eq_true] using read
  have dotValue := dot_word rest (inputACandidate16 256 t.s15) (inputBCandidate16 t.s15)
    (0 : Fin 256) (1 : Fin 2048) packedBackwardInput packedBackwardWeight left right
  rw [new_backward_dot] at dotValue
  have cell := dotCellCandidate16 (witnessRest rest) 256 t.s15 (0 : Fin 256) (1 : Fin 2048)
  have position : (0 : Fin 256).val*2048+(1 : Fin 2048).val=1 := by decide +kernel
  rw [position] at cell
  have stored := cast_dot_observation rest ((execCandidate16 (witnessRest rest) 256 t.s15).val.mem "candidate_vmm_3" 1) _ (FP.add .ieeeValue gateTerm upTerm) cell dotValue
  exact read_word (after_store t.r16 (execCandidate16 (witnessRest rest) 256 t.s15) "candidate_vmm_3" 1 _ stored)

attribute [local irreducible] execCandidate17 in
theorem witnessCandidate (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState) :
    t.s17.mem "out" 1=Cell.mk .bf16 (value16 newWord) := by
  let i : Fin 524288 := ⟨1,by decide⟩
  have h := endingCandidate16 rest t
  have address := final_offset i rfl
  have selected := scalarCellCandidate17 rest 524288 t.s16 i newWord (by rw [address]; exact h)
  exact after_store t.r17 (execCandidate17 (witnessRest rest) 524288 t.s16) "out" 1 _ selected

#axiomsClean packed_gradient_cell
#axiomsClean witnessPackedGradient
#axiomsClean endingCandidate16
#axiomsClean witnessCandidate
end
end VeriTile.Triton.FP.MLPBackwardDX
