import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.TraceCandidate
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell10
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Transfer

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

attribute [local irreducible] execCandidate0 in
theorem witnessWeightCandidate0 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s0.mem "candidate_vmul" i).read .bf16=value16 (weigh (rawGate i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 2048) % 6144) * 2048) + (k.val % 2048))=i := by dsimp [k]; omega
  have input : (initialState.mem "parameter0" i).read .bf16=value16 (rawGate i) := by

    exact initial_gate i
  have current := weightCellCandidate0 rest 12582912 initialState k (rawGate i) (by rw [address]; exact input)
  exact read_word (after_store t.r0 (execCandidate0 (witnessRest rest) 12582912 initialState)
    "candidate_vmul" i _ current)

#axiomsClean witnessWeightCandidate0

attribute [local irreducible] execCandidate1 in
theorem witnessWeightCandidate1 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s1.mem "candidate_vmul_1" i).read .bf16=value16 (weigh (rawUp i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 2048) % 6144) * 2048) + (k.val % 2048))=i := by dsimp [k]; omega
  have input : (t.s0.mem "parameter1" i).read .bf16=value16 (rawUp i) := by
    rw [frameRunCandidate0 (witnessRest rest) initialState t.s0 t.r0 "parameter1" i (Or.inl (by decide))]
    exact initial_up i
  have current := weightCellCandidate1 rest 12582912 t.s0 k (rawUp i) (by rw [address]; exact input)
  exact read_word (after_store t.r1 (execCandidate1 (witnessRest rest) 12582912 t.s0)
    "candidate_vmul_1" i _ current)

#axiomsClean witnessWeightCandidate1

attribute [local irreducible] execCandidate2 in
theorem witnessWeightCandidate2 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s2.mem "candidate_vmul_2" i).read .bf16=value16 (weigh (rawDown i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 6144) % 2048) * 6144) + (k.val % 6144))=i := by dsimp [k]; omega
  have input : (t.s1.mem "parameter2" i).read .bf16=value16 (rawDown i) := by
    rw [frameRunCandidate1 (witnessRest rest) t.s0 t.s1 t.r1 "parameter2" i (Or.inl (by decide))]
    rw [frameRunCandidate0 (witnessRest rest) initialState t.s0 t.r0 "parameter2" i (Or.inl (by decide))]
    exact initial_down i
  have current := weightCellCandidate2 rest 12582912 t.s1 k (rawDown i) (by rw [address]; exact input)
  exact read_word (after_store t.r2 (execCandidate2 (witnessRest rest) 12582912 t.s1)
    "candidate_vmul_2" i _ current)

#axiomsClean witnessWeightCandidate2

theorem input0AtCandidate0 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s0.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate0 (witnessRest rest) initialState t.s0 t.r0 "input0" i (Or.inl (by decide))]
  exact initial_activation i

theorem input0AtCandidate1 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s1.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate1 (witnessRest rest) t.s0 t.s1 t.r1 "input0" i (Or.inl (by decide))]
  exact input0AtCandidate0 rest t i

theorem input0AtCandidate2 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s2.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate2 (witnessRest rest) t.s1 t.s2 t.r2 "input0" i (Or.inl (by decide))]
  exact input0AtCandidate1 rest t i

theorem input0AtCandidate3 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s3.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate3 (witnessRest rest) t.s2 t.s3 t.r3 "input0" i (Or.inl (by decide))]
  exact input0AtCandidate2 rest t i

theorem input1AtCandidate0 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s0.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate0 (witnessRest rest) initialState t.s0 t.r0 "input1" i (Or.inl (by decide))]
  exact initial_upstream i

theorem input1AtCandidate1 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s1.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate1 (witnessRest rest) t.s0 t.s1 t.r1 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate0 rest t i

theorem input1AtCandidate2 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s2.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate2 (witnessRest rest) t.s1 t.s2 t.r2 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate1 rest t i

theorem input1AtCandidate3 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s3.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate3 (witnessRest rest) t.s2 t.s3 t.r3 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate2 rest t i

theorem input1AtCandidate4 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s4.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate4 (witnessRest rest) t.s3 t.s4 t.r4 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate3 rest t i

theorem input1AtCandidate5 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s5.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate5 (witnessRest rest) t.s4 t.s5 t.r5 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate4 rest t i

theorem input1AtCandidate6 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s6.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate6 (witnessRest rest) t.s5 t.s6 t.r6 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate5 rest t i

theorem input1AtCandidate7 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (i : Nat) : (t.s7.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunCandidate7 (witnessRest rest) t.s6 t.s7 t.r7 "input1" i (Or.inl (by decide))]
  exact input1AtCandidate6 rest t i

end
end VeriTile.Triton.FP.MLPBackwardDX
