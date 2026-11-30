import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.PackedWeights
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell11
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell12

import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.SampleFolds

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] execCandidate4 in
theorem forwardCandidate4 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 12288) :
    (t.s4.mem "candidate_vmm" c.val).read .bf16=value16 (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144)) := by
  have hc := c.isLt
  let weightWord := fun j : Fin 2048=>if c.val<6144 then weigh (rawGate (c.val*2048+j.val)) else weigh (rawUp ((c.val-6144)*2048+j.val))
  have readingA (j : Fin 2048) :
      inputACandidate4 256 t.s3 (0,j,PUnit.unit) = value16 (activationInput j.val) := by
    have hj:=j.isLt
    have divisor : j.val/262144=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputACandidate4,Fin.val_zero,Nat.zero_mul,Nat.zero_add,divisor,Nat.zero_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    exact input0AtCandidate3 rest t j.val
  have readingB (j : Fin 2048) :
      inputBCandidate4 t.s3 (j,c,PUnit.unit) = value16 (weightWord j) := by
    have hj:=j.isLt
    simp only [inputBCandidate4,weightWord,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    by_cases lower : c.val < 6144
    · simpa only [if_pos lower] using witnessPackedWeight rest t c j
    · simpa only [if_neg lower] using witnessPackedWeight rest t c j
  have sampled (j : Fin 2048) : SampleWeight (weightWord j) := by
    by_cases h : c.val<6144
    · simpa [weightWord,h] using raw_gate_weights (c.val*2048+j.val)
    · simpa [weightWord,h] using raw_up_weights ((c.val-6144)*2048+j.val)
  have expected : (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144))=positiveGate ∨
      (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144))=positiveUp ∨ (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144))=positiveDY ∨ (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144))=zero16 := by
    by_cases h : c.val<6144
    · simpa [h] using sample_expected positiveGate c.val (Or.inl rfl)
    · simpa [h] using sample_expected positiveUp (c.val-6144) (Or.inr (Or.inl rfl))
  have first : weightWord 0=(if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144)) := by
    by_cases h : c.val<6144
    · simpa [weightWord,h] using sample_gate_first (⟨c.val,h⟩ : Fin 6144)
    · have lt : c.val-6144<6144 := by omega
      simpa [weightWord,h] using sample_up_first (⟨c.val-6144,lt⟩ : Fin 6144)
  have dotValue := dot_word rest (inputACandidate4 256 t.s3) (inputBCandidate4 t.s3)
    (0 : Fin 256) c (fun j=>activationInput j.val) weightWord readingA readingB
  have narrow := dot_sample_forward 2047 weightWord sampled _ expected first
  have observed := dotCellCandidate4 (witnessRest rest) 256 t.s3 (0 : Fin 256) c
  have stored : (execCandidate4 (witnessRest rest) 256 t.s3).val.mem "candidate_vmm" c.val =
      Cell.mk .bf16 (value16 (if c.val<6144 then sampleWord positiveGate c.val else sampleWord positiveUp (c.val-6144))) := by
    have same := observed
    rw [dotValue] at same
    have typed := (congrArg (fun w=> Cell.mk .bf16 (value16 w)) narrow)
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using same.trans typed
  exact read_word (after_store t.r4 (execCandidate4 (witnessRest rest) 256 t.s3) "candidate_vmm" c.val _ stored)

#axiomsClean forwardCandidate4

attribute [local irreducible] execCandidate8 in
theorem forwardCandidate8 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s8.mem "candidate_vmm_2" c.val).read .bf16=value16 (sampleWord positiveDY c.val) := by
  have hc := c.isLt
  let weightWord := fun j : Fin 2048=>weigh (rawDown (j.val*6144+c.val))
  have readingA (j : Fin 2048) :
      inputACandidate8 256 t.s7 (0,j,PUnit.unit) = value16 (activationInput j.val) := by
    have hj:=j.isLt
    have divisor : j.val/262144=0 := Nat.div_eq_of_lt (by omega)
    simp only [inputACandidate8,Fin.val_zero,Nat.zero_mul,Nat.zero_add,divisor,Nat.zero_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    exact input1AtCandidate7 rest t j.val
  have readingB (j : Fin 2048) :
      inputBCandidate8 t.s7 (j,c,PUnit.unit) = value16 (weightWord j) := by
    have hj:=j.isLt
    simp only [inputBCandidate8,weightWord,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    rw [frameRunCandidate7 (witnessRest rest) t.s6 t.s7 t.r7 "candidate_vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunCandidate6 (witnessRest rest) t.s5 t.s6 t.r6 "candidate_vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunCandidate5 (witnessRest rest) t.s4 t.s5 t.r5 "candidate_vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunCandidate4 (witnessRest rest) t.s3 t.s4 t.r4 "candidate_vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    rw [frameRunCandidate3 (witnessRest rest) t.s2 t.s3 t.r3 "candidate_vmul_2" (j.val*6144+c.val) (Or.inl (by decide))]
    exact witnessWeightCandidate2 rest t (j.val*6144+c.val) (by omega)
  have sampled (j : Fin 2048) : SampleWeight (weightWord j) := by
    exact raw_down_weights (j.val*6144+c.val)
  have expected : (sampleWord positiveDY c.val)=positiveGate ∨
      (sampleWord positiveDY c.val)=positiveUp ∨ (sampleWord positiveDY c.val)=positiveDY ∨ (sampleWord positiveDY c.val)=zero16 := by
    exact sample_expected _ _ (Or.inr (Or.inr rfl))
  have first : weightWord 0=(sampleWord positiveDY c.val) := by
    simpa [weightWord] using sample_down_first c
  have dotValue := dot_word rest (inputACandidate8 256 t.s7) (inputBCandidate8 t.s7)
    (0 : Fin 256) c (fun j=>activationInput j.val) weightWord readingA readingB
  have narrow := dot_sample_forward 2047 weightWord sampled _ expected first
  have observed := dotCellCandidate8 (witnessRest rest) 256 t.s7 (0 : Fin 256) c
  have stored : (execCandidate8 (witnessRest rest) 256 t.s7).val.mem "candidate_vmm_2" c.val =
      Cell.mk .bf16 (value16 (sampleWord positiveDY c.val)) := by
    have same := observed
    rw [dotValue] at same
    have typed := (congrArg (fun w=> Cell.mk .bf16 (value16 w)) narrow)
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using same.trans typed
  exact read_word (after_store t.r8 (execCandidate8 (witnessRest rest) 256 t.s7) "candidate_vmm_2" c.val _ stored)

#axiomsClean forwardCandidate8

end
end VeriTile.Triton.FP.MLPBackwardDX
