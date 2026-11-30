import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.TraceOriginal
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ReadCell00
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Transfer

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

attribute [local irreducible] execOriginal0 in
theorem witnessWeightOriginal0 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s0.mem "vmul" i).read .bf16=value16 (weigh (rawGate i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 2048) % 6144) * 2048) + (k.val % 2048))=i := by dsimp [k]; omega
  have input : (initialState.mem "parameter0" i).read .bf16=value16 (rawGate i) := by

    exact initial_gate i
  have current := weightCellOriginal0 rest 12582912 initialState k (rawGate i) (by rw [address]; exact input)
  exact read_word (after_store t.r0 (execOriginal0 (witnessRest rest) 12582912 initialState)
    "vmul" i _ current)

#axiomsClean witnessWeightOriginal0

attribute [local irreducible] execOriginal1 in
theorem witnessWeightOriginal1 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s1.mem "vmul_1" i).read .bf16=value16 (weigh (rawUp i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 2048) % 6144) * 2048) + (k.val % 2048))=i := by dsimp [k]; omega
  have input : (t.s0.mem "parameter1" i).read .bf16=value16 (rawUp i) := by
    rw [frameRunOriginal0 (witnessRest rest) initialState t.s0 t.r0 "parameter1" i (Or.inl (by decide))]
    exact initial_up i
  have current := weightCellOriginal1 rest 12582912 t.s0 k (rawUp i) (by rw [address]; exact input)
  exact read_word (after_store t.r1 (execOriginal1 (witnessRest rest) 12582912 t.s0)
    "vmul_1" i _ current)

#axiomsClean witnessWeightOriginal1

attribute [local irreducible] execOriginal2 in
theorem witnessWeightOriginal2 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) (bound : i<12582912) :
    (t.s2.mem "vmul_2" i).read .bf16=value16 (weigh (rawDown i)) := by
  let k : Fin 12582912 := ⟨i,bound⟩
  have address : ((((k.val / 6144) % 2048) * 6144) + (k.val % 6144))=i := by dsimp [k]; omega
  have input : (t.s1.mem "parameter2" i).read .bf16=value16 (rawDown i) := by
    rw [frameRunOriginal1 (witnessRest rest) t.s0 t.s1 t.r1 "parameter2" i (Or.inl (by decide))]
    rw [frameRunOriginal0 (witnessRest rest) initialState t.s0 t.r0 "parameter2" i (Or.inl (by decide))]
    exact initial_down i
  have current := weightCellOriginal2 rest 12582912 t.s1 k (rawDown i) (by rw [address]; exact input)
  exact read_word (after_store t.r2 (execOriginal2 (witnessRest rest) 12582912 t.s1)
    "vmul_2" i _ current)

#axiomsClean witnessWeightOriginal2

theorem input0AtOriginal0 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s0.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal0 (witnessRest rest) initialState t.s0 t.r0 "input0" i (Or.inl (by decide))]
  exact initial_activation i

theorem input0AtOriginal1 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s1.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal1 (witnessRest rest) t.s0 t.s1 t.r1 "input0" i (Or.inl (by decide))]
  exact input0AtOriginal0 rest t i

theorem input0AtOriginal2 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s2.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2 "input0" i (Or.inl (by decide))]
  exact input0AtOriginal1 rest t i

theorem input0AtOriginal3 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s3.mem "input0" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3 "input0" i (Or.inl (by decide))]
  exact input0AtOriginal2 rest t i

theorem input1AtOriginal0 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s0.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal0 (witnessRest rest) initialState t.s0 t.r0 "input1" i (Or.inl (by decide))]
  exact initial_upstream i

theorem input1AtOriginal1 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s1.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal1 (witnessRest rest) t.s0 t.s1 t.r1 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal0 rest t i

theorem input1AtOriginal2 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s2.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal2 (witnessRest rest) t.s1 t.s2 t.r2 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal1 rest t i

theorem input1AtOriginal3 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s3.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal3 (witnessRest rest) t.s2 t.s3 t.r3 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal2 rest t i

theorem input1AtOriginal4 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s4.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal4 (witnessRest rest) t.s3 t.s4 t.r4 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal3 rest t i

theorem input1AtOriginal5 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s5.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal5 (witnessRest rest) t.s4 t.s5 t.r5 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal4 rest t i

theorem input1AtOriginal6 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s6.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal5 rest t i

theorem input1AtOriginal7 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (i : Nat) : (t.s7.mem "input1" i).read .bf16=value16 (activationInput i) := by
  rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7 "input1" i (Or.inl (by decide))]
  exact input1AtOriginal6 rest t i

end
end VeriTile.Triton.FP.MLPBackwardDX
