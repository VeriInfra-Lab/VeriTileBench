import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.WeightsOriginal
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell00
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell01
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell02

import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.SampleFolds

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] execOriginal3 in
theorem forwardOriginal3 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s3.mem "vmm" c.val).read .bf16=value16 (sampleWord positiveGate c.val) := by
  have hc := c.isLt
  let weightWord := fun j : Fin 2048=>weigh (rawGate (c.val*2048+j.val))
  have readingA (j : Fin 2048) :
      inputAOriginal3 256 t.s2 (0,j,PUnit.unit) = value16 (activationInput j.val) := by
    have hj:=j.isLt
    have divisor : j.val/262144=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputAOriginal3,Fin.val_zero,Nat.zero_mul,Nat.zero_add,divisor,Nat.zero_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    exact input0AtOriginal2 rest t j.val
  have readingB (j : Fin 2048) :
      inputBOriginal3 t.s2 (j,c,PUnit.unit) = value16 (weightWord j) := by
    have hj:=j.isLt
    simp only [inputBOriginal3,weightWord,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2 "vmul" (c.val*2048+j.val) (Or.inl (by decide))]
    rw [frameRunOriginal1 (witnessRest rest) t.s0 t.s1 t.r1 "vmul" (c.val*2048+j.val) (Or.inl (by decide))]
    exact witnessWeightOriginal0 rest t (c.val*2048+j.val) (by omega)
  have sampled (j : Fin 2048) : SampleWeight (weightWord j) := by
    exact raw_gate_weights (c.val*2048+j.val)
  have expected : (sampleWord positiveGate c.val)=positiveGate ∨
      (sampleWord positiveGate c.val)=positiveUp ∨ (sampleWord positiveGate c.val)=positiveDY ∨ (sampleWord positiveGate c.val)=zero16 := by
    exact sample_expected _ _ (Or.inl rfl)
  have first : weightWord 0=(sampleWord positiveGate c.val) := by
    simpa [weightWord] using sample_gate_first c
  have dotValue := dot_word rest (inputAOriginal3 256 t.s2) (inputBOriginal3 t.s2)
    (0 : Fin 256) c (fun j=>activationInput j.val) weightWord readingA readingB
  have narrow := dot_sample_forward 2047 weightWord sampled _ expected first
  have observed := dotCellOriginal3 (witnessRest rest) 256 t.s2 (0 : Fin 256) c
  have stored : (execOriginal3 (witnessRest rest) 256 t.s2).val.mem "vmm" c.val =
      Cell.mk .bf16 (value16 (sampleWord positiveGate c.val)) := by
    have same := observed
    rw [dotValue] at same
    have typed := (congrArg (fun w=> Cell.mk .bf16 (value16 w)) narrow)
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using same.trans typed
  exact read_word (after_store t.r3 (execOriginal3 (witnessRest rest) 256 t.s2) "vmm" c.val _ stored)

#axiomsClean forwardOriginal3

attribute [local irreducible] execOriginal4 in
theorem forwardOriginal4 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s4.mem "vmm_1" c.val).read .bf16=value16 (sampleWord positiveUp c.val) := by
  have hc := c.isLt
  let weightWord := fun j : Fin 2048=>weigh (rawUp (c.val*2048+j.val))
  have readingA (j : Fin 2048) :
      inputAOriginal4 256 t.s3 (0,j,PUnit.unit) = value16 (activationInput j.val) := by
    have hj:=j.isLt
    have divisor : j.val/262144=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputAOriginal4,Fin.val_zero,Nat.zero_mul,Nat.zero_add,divisor,Nat.zero_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    exact input0AtOriginal3 rest t j.val
  have readingB (j : Fin 2048) :
      inputBOriginal4 t.s3 (j,c,PUnit.unit) = value16 (weightWord j) := by
    have hj:=j.isLt
    simp only [inputBOriginal4,weightWord,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3 "vmul_1" (c.val*2048+j.val) (Or.inl (by decide))]
    rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2 "vmul_1" (c.val*2048+j.val) (Or.inl (by decide))]
    exact witnessWeightOriginal1 rest t (c.val*2048+j.val) (by omega)
  have sampled (j : Fin 2048) : SampleWeight (weightWord j) := by
    exact raw_up_weights (c.val*2048+j.val)
  have expected : (sampleWord positiveUp c.val)=positiveGate ∨
      (sampleWord positiveUp c.val)=positiveUp ∨ (sampleWord positiveUp c.val)=positiveDY ∨ (sampleWord positiveUp c.val)=zero16 := by
    exact sample_expected _ _ (Or.inr (Or.inl rfl))
  have first : weightWord 0=(sampleWord positiveUp c.val) := by
    simpa [weightWord] using sample_up_first c
  have dotValue := dot_word rest (inputAOriginal4 256 t.s3) (inputBOriginal4 t.s3)
    (0 : Fin 256) c (fun j=>activationInput j.val) weightWord readingA readingB
  have narrow := dot_sample_forward 2047 weightWord sampled _ expected first
  have observed := dotCellOriginal4 (witnessRest rest) 256 t.s3 (0 : Fin 256) c
  have stored : (execOriginal4 (witnessRest rest) 256 t.s3).val.mem "vmm_1" c.val =
      Cell.mk .bf16 (value16 (sampleWord positiveUp c.val)) := by
    have same := observed
    rw [dotValue] at same
    have typed := (congrArg (fun w=> Cell.mk .bf16 (value16 w)) narrow)
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using same.trans typed
  exact read_word (after_store t.r4 (execOriginal4 (witnessRest rest) 256 t.s3) "vmm_1" c.val _ stored)

#axiomsClean forwardOriginal4

attribute [local irreducible] execOriginal8 in
theorem forwardOriginal8 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s8.mem "vmm_3" c.val).read .bf16=value16 (sampleWord positiveDY c.val) := by
  have hc := c.isLt
  let weightWord := fun j : Fin 2048=>weigh (rawDown (j.val*6144+c.val))
  have readingA (j : Fin 2048) :
      inputAOriginal8 256 t.s7 (0,j,PUnit.unit) = value16 (activationInput j.val) := by
    have hj:=j.isLt
    have divisor : j.val/262144=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputAOriginal8,Fin.val_zero,Nat.zero_mul,Nat.zero_add,divisor,Nat.zero_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    exact input1AtOriginal7 rest t j.val
  have readingB (j : Fin 2048) :
      inputBOriginal8 t.s7 (j,c,PUnit.unit) = value16 (weightWord j) := by
    have hj:=j.isLt
    simp only [inputBOriginal8,weightWord,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7 "vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6 "vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunOriginal5 (witnessRest rest) t.s4 t.s5 t.r5 "vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunOriginal4 (witnessRest rest) t.s3 t.s4 t.r4 "vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3 "vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    exact witnessWeightOriginal2 rest t (j.val*6144+c.val) (by omega)
  have sampled (j : Fin 2048) : SampleWeight (weightWord j) := by
    exact raw_down_weights (j.val*6144+c.val)
  have expected : (sampleWord positiveDY c.val)=positiveGate ∨
      (sampleWord positiveDY c.val)=positiveUp ∨ (sampleWord positiveDY c.val)=positiveDY ∨ (sampleWord positiveDY c.val)=zero16 := by
    exact sample_expected _ _ (Or.inr (Or.inr rfl))
  have first : weightWord 0=(sampleWord positiveDY c.val) := by
    simpa [weightWord] using sample_down_first c
  have dotValue := dot_word rest (inputAOriginal8 256 t.s7) (inputBOriginal8 t.s7)
    (0 : Fin 256) c (fun j=>activationInput j.val) weightWord readingA readingB
  have narrow := dot_sample_forward 2047 weightWord sampled _ expected first
  have observed := dotCellOriginal8 (witnessRest rest) 256 t.s7 (0 : Fin 256) c
  have stored : (execOriginal8 (witnessRest rest) 256 t.s7).val.mem "vmm_3" c.val =
      Cell.mk .bf16 (value16 (sampleWord positiveDY c.val)) := by
    have same := observed
    rw [dotValue] at same
    have typed := (congrArg (fun w=> Cell.mk .bf16 (value16 w)) narrow)
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using same.trans typed
  exact read_word (after_store t.r8 (execOriginal8 (witnessRest rest) 256 t.s7) "vmm_3" c.val _ stored)

#axiomsClean forwardOriginal8

end
end VeriTile.Triton.FP.MLPBackwardDX
