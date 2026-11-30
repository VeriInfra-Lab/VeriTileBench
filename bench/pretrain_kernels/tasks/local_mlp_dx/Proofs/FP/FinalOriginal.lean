import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Observation
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.GradientOriginal
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.FinalWords
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell03
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell04
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarOriginal4

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 11800000
set_option linter.unusedSimpArgs false

attribute [local irreducible] execOriginal15 in
theorem endingOriginal15 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState) :
    (t.s15.mem "vmm_4" 1).read .bf16=value16 (FP.cast .bf16 .ieeeValue upTerm) := by
  have left (i : Fin 6144) :
      inputAOriginal15 256 t.s14 (0,i,PUnit.unit)=value16 (backwardInput Bool.false i.val) := by
    have hi := i.isLt
    have outside : i.val/786432=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputAOriginal15,Fin.val_zero,Nat.zero_mul,Nat.zero_add,outside,Nat.div_eq_of_lt hi,
      Nat.zero_mod,Nat.mod_eq_of_lt hi,backwardInput,Bool.false_eq_true,if_false,if_true]
    rw [frameRunOriginal14 (witnessRest rest) t.s13 t.s14 t.r14 "vto_copy_4" i.val (Or.inl (by decide))]
    rw [frameRunOriginal13 (witnessRest rest) t.s12 t.s13 t.r13 "vto_copy_4" i.val (Or.inl (by decide))]
    exact gradientOriginal12 rest t i
  have right (i : Fin 6144) :
      inputBOriginal15 t.s14 (i,1,PUnit.unit)=value16 (backwardWeight Bool.false i.val) := by
    have hi := i.isLt
    have one : (1 : Fin 2048).val%2048=1 := by decide
    simp only [inputBOriginal15,Nat.mod_eq_of_lt hi,one,backwardWeight,Bool.false_eq_true,if_false,if_true]
    rw [frameRunOriginal14 (witnessRest rest) t.s13 t.s14 t.r14
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal13 (witnessRest rest) t.s12 t.s13 t.r13
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal12 (witnessRest rest) t.s11 t.s12 t.r12
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal11 (witnessRest rest) t.s10 t.s11 t.r11
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal10 (witnessRest rest) t.s9 t.s10 t.r10
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal9 (witnessRest rest) t.s8 t.s9 t.r9
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal8 (witnessRest rest) t.s7 t.s8 t.r8
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal5 (witnessRest rest) t.s4 t.s5 t.r5
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal4 (witnessRest rest) t.s3 t.s4 t.r4
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2
      "vmul_1" (i.val*2048+1) (Or.inl (by decide))]
    exact witnessWeightOriginal1 rest t (i.val*2048+1) (by omega)
  have dotValue := dot_word rest (inputAOriginal15 256 t.s14) (inputBOriginal15 t.s14)
    (0 : Fin 256) (1 : Fin 2048) _ _ left right
  rw [old_up_dot] at dotValue
  have cell := dotCellOriginal15 (witnessRest rest) 256 t.s14 (0 : Fin 256) (1 : Fin 2048)
  have position : (0 : Fin 256).val*2048+(1 : Fin 2048).val=1 := by decide +kernel
  rw [position] at cell
  have stored := cast_dot_observation rest ((execOriginal15 (witnessRest rest) 256 t.s14).val.mem "vmm_4" 1) _ (upTerm) cell dotValue
  exact read_word (after_store t.r15 (execOriginal15 (witnessRest rest) 256 t.s14) "vmm_4" 1 _ stored)

#axiomsClean endingOriginal15

attribute [local irreducible] execOriginal16 in
theorem endingOriginal16 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState) :
    (t.s16.mem "vmm_5" 1).read .bf16=value16 (FP.cast .bf16 .ieeeValue gateTerm) := by
  have left (i : Fin 6144) :
      inputAOriginal16 256 t.s15 (0,i,PUnit.unit)=value16 (backwardInput Bool.true i.val) := by
    have hi := i.isLt
    have outside : i.val/786432=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputAOriginal16,Fin.val_zero,Nat.zero_mul,Nat.zero_add,outside,Nat.div_eq_of_lt hi,
      Nat.zero_mod,Nat.mod_eq_of_lt hi,backwardInput,Bool.false_eq_true,if_false,if_true]
    rw [frameRunOriginal15 (witnessRest rest) t.s14 t.s15 t.r15 "vto_copy_5" i.val (Or.inl (by decide))]
    exact gradientOriginal14 rest t i
  have right (i : Fin 6144) :
      inputBOriginal16 t.s15 (i,1,PUnit.unit)=value16 (backwardWeight Bool.true i.val) := by
    have hi := i.isLt
    have one : (1 : Fin 2048).val%2048=1 := by decide
    simp only [inputBOriginal16,Nat.mod_eq_of_lt hi,one,backwardWeight,Bool.false_eq_true,if_false,if_true]
    rw [frameRunOriginal15 (witnessRest rest) t.s14 t.s15 t.r15
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal14 (witnessRest rest) t.s13 t.s14 t.r14
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal13 (witnessRest rest) t.s12 t.s13 t.r13
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal12 (witnessRest rest) t.s11 t.s12 t.r12
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal11 (witnessRest rest) t.s10 t.s11 t.r11
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal10 (witnessRest rest) t.s9 t.s10 t.r10
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal9 (witnessRest rest) t.s8 t.s9 t.r9
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal8 (witnessRest rest) t.s7 t.s8 t.r8
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal5 (witnessRest rest) t.s4 t.s5 t.r5
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal4 (witnessRest rest) t.s3 t.s4 t.r4
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    rw [frameRunOriginal1 (witnessRest rest) t.s0 t.s1 t.r1
      "vmul" (i.val*2048+1) (Or.inl (by decide))]
    exact witnessWeightOriginal0 rest t (i.val*2048+1) (by omega)
  have dotValue := dot_word rest (inputAOriginal16 256 t.s15) (inputBOriginal16 t.s15)
    (0 : Fin 256) (1 : Fin 2048) _ _ left right
  rw [old_gate_dot] at dotValue
  have cell := dotCellOriginal16 (witnessRest rest) 256 t.s15 (0 : Fin 256) (1 : Fin 2048)
  have position : (0 : Fin 256).val*2048+(1 : Fin 2048).val=1 := by decide +kernel
  rw [position] at cell
  have stored := cast_dot_observation rest ((execOriginal16 (witnessRest rest) 256 t.s15).val.mem "vmm_5" 1) _ (gateTerm) cell dotValue
  exact read_word (after_store t.r16 (execOriginal16 (witnessRest rest) 256 t.s15) "vmm_5" 1 _ stored)

#axiomsClean endingOriginal16

attribute [local irreducible] execOriginal17 execOriginal18 in
theorem witnessOriginal (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState) :
    t.s18.mem "out" 1=Cell.mk .bf16 (value16 oldWord) := by
  let index : Fin 524288 := ⟨1,by decide⟩
  have first : (t.s16.mem "vmm_4" 1).read .bf16=value16 (FP.cast .bf16 .ieeeValue upTerm) := by
    rw [frameRunOriginal16 (witnessRest rest) t.s15 t.s16 t.r16 "vmm_4" 1 (Or.inl (by decide))]
    exact endingOriginal15 rest t
  have second := endingOriginal16 rest t
  have address := final_offset index rfl
  have store := scalarCellOriginal17 rest 524288 t.s16 index _ _ (by rw [address]; exact first) (by rw [address]; exact second)
  have h := after_store t.r17 (execOriginal17 (witnessRest rest) 524288 t.s16) "vadd" 1 _ store
  have final := scalarCellOriginal18 rest 524288 t.s17 index oldWord (by rw [address]; exact read_word h)
  exact after_store t.r18 (execOriginal18 (witnessRest rest) 524288 t.s17) "out" 1 _ final

#axiomsClean witnessOriginal
end
end VeriTile.Triton.FP.MLPBackwardDX
