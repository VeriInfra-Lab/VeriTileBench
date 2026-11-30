import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ForwardOriginal
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarOriginal1
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarOriginal2
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarOriginal3

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

attribute [local irreducible] execOriginal5 in
theorem gradientOriginal5 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s5.mem "vto_copy" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s4.mem "vmm" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .bf16=value16 (sampleWord positiveGate c.val) := by
    rw [addrA]
    rw [frameRunOriginal4 (witnessRest rest) t.s3 t.s4 t.r4
          "vmm" c.val (Or.inl (by decide))]
    exact forwardOriginal3 rest t c
  have write := scalarCellOriginal5 rest 1572864 t.s4 j (sampleWord positiveGate c.val) inputA
  exact read_word (after_store t.r5 (execOriginal5 (witnessRest rest) 1572864 t.s4)
    "vto_copy" c.val _ write)

#axiomsClean gradientOriginal5

attribute [local irreducible] execOriginal6 in
theorem gradientOriginal6 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s6.mem "vsilu" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s5.mem "vto_copy" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrA]
    exact gradientOriginal5 rest t c
  have write := scalarCellOriginal6 rest 1572864 t.s5 j (widen (sampleWord positiveGate c.val)) (sampleSigma c.val) inputA (fun precision=>sigma_word rest precision c.val)
  rw [sample_silu c.val] at write
  exact read_word (after_store t.r6 (execOriginal6 (witnessRest rest) 1572864 t.s5)
    "vsilu" c.val _ write)

#axiomsClean gradientOriginal6

attribute [local irreducible] execOriginal7 in
theorem gradientOriginal7 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s7.mem "vto_copy_1" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s6.mem "vmm_1" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .bf16=value16 (sampleWord positiveUp c.val) := by
    rw [addrA]
    rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6
          "vmm_1" c.val (Or.inl (by decide))]
    rw [frameRunOriginal5 (witnessRest rest) t.s4 t.s5 t.r5
          "vmm_1" c.val (Or.inl (by decide))]
    exact forwardOriginal4 rest t c
  have write := scalarCellOriginal7 rest 1572864 t.s6 j (sampleWord positiveUp c.val) inputA
  exact read_word (after_store t.r7 (execOriginal7 (witnessRest rest) 1572864 t.s6)
    "vto_copy_1" c.val _ write)

#axiomsClean gradientOriginal7

attribute [local irreducible] execOriginal9 in
theorem gradientOriginal9 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s9.mem "vto_copy_3" c.val).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s8.mem "vmm_3" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .bf16=value16 (sampleWord positiveDY c.val) := by
    rw [addrA]
    exact forwardOriginal8 rest t c
  have write := scalarCellOriginal9 rest 1572864 t.s8 j (sampleWord positiveDY c.val) inputA
  exact read_word (after_store t.r9 (execOriginal9 (witnessRest rest) 1572864 t.s8)
    "vto_copy_3" c.val _ write)

#axiomsClean gradientOriginal9

attribute [local irreducible] execOriginal10 in
theorem gradientOriginal10 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s10.mem "vmul_4" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s9.mem "vto_copy_3" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
    rw [addrA]
    exact gradientOriginal9 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s9.mem "vsilu" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrB]
    rw [frameRunOriginal9 (witnessRest rest) t.s8 t.s9 t.r9
          "vsilu" c.val (Or.inl (by decide))]
    rw [frameRunOriginal8 (witnessRest rest) t.s7 t.s8 t.r8
          "vsilu" c.val (Or.inl (by decide))]
    rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7
          "vsilu" c.val (Or.inl (by decide))]
    exact gradientOriginal6 rest t c
  have write := scalarCellOriginal10 rest 1572864 t.s9 j (widen (sampleWord positiveDY c.val)) (widen (sampleWord positiveGate c.val)) inputA inputB
  rw [sample_upstream_gate c.val] at write
  exact read_word (after_store t.r10 (execOriginal10 (witnessRest rest) 1572864 t.s9)
    "vmul_4" c.val _ write)

#axiomsClean gradientOriginal10

attribute [local irreducible] execOriginal11 in
theorem gradientOriginal11 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s11.mem "vmul_5" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s10.mem "vto_copy_3" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
    rw [addrA]
    rw [frameRunOriginal10 (witnessRest rest) t.s9 t.s10 t.r10
          "vto_copy_3" c.val (Or.inl (by decide))]
    exact gradientOriginal9 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s10.mem "vto_copy_1" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrB]
    rw [frameRunOriginal10 (witnessRest rest) t.s9 t.s10 t.r10
          "vto_copy_1" c.val (Or.inl (by decide))]
    rw [frameRunOriginal9 (witnessRest rest) t.s8 t.s9 t.r9
          "vto_copy_1" c.val (Or.inl (by decide))]
    rw [frameRunOriginal8 (witnessRest rest) t.s7 t.s8 t.r8
          "vto_copy_1" c.val (Or.inl (by decide))]
    exact gradientOriginal7 rest t c
  have write := scalarCellOriginal11 rest 1572864 t.s10 j (widen (sampleWord positiveDY c.val)) (widen (sampleWord positiveUp c.val)) inputA inputB
  rw [sample_upstream_up c.val] at write
  exact read_word (after_store t.r11 (execOriginal11 (witnessRest rest) 1572864 t.s10)
    "vmul_5" c.val _ write)

#axiomsClean gradientOriginal11

attribute [local irreducible] execOriginal12 in
theorem gradientOriginal12 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s12.mem "vto_copy_4" c.val).read .bf16=value16 (sampleWord positiveGate c.val) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s11.mem "vmul_4" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrA]
    rw [frameRunOriginal11 (witnessRest rest) t.s10 t.s11 t.r11
          "vmul_4" c.val (Or.inl (by decide))]
    exact gradientOriginal10 rest t c
  have write := scalarCellOriginal12 rest 1572864 t.s11 j (widen (sampleWord positiveGate c.val)) inputA
  rw [sample_narrow c.val positiveGate (Or.inl rfl)] at write
  exact read_word (after_store t.r12 (execOriginal12 (witnessRest rest) 1572864 t.s11)
    "vto_copy_4" c.val _ write)

#axiomsClean gradientOriginal12

attribute [local irreducible] execOriginal13 in
theorem gradientOriginal13 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s13.mem "vsilu_backward" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s12.mem "vmul_5" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrA]
    rw [frameRunOriginal12 (witnessRest rest) t.s11 t.s12 t.r12
          "vmul_5" c.val (Or.inl (by decide))]
    exact gradientOriginal11 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s12.mem "vto_copy" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrB]
    rw [frameRunOriginal12 (witnessRest rest) t.s11 t.s12 t.r12
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal11 (witnessRest rest) t.s10 t.s11 t.r11
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal10 (witnessRest rest) t.s9 t.s10 t.r10
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal9 (witnessRest rest) t.s8 t.s9 t.r9
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal8 (witnessRest rest) t.s7 t.s8 t.r8
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal7 (witnessRest rest) t.s6 t.s7 t.r7
          "vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunOriginal6 (witnessRest rest) t.s5 t.s6 t.r6
          "vto_copy" c.val (Or.inl (by decide))]
    exact gradientOriginal5 rest t c
  have write := scalarCellOriginal13 rest 1572864 t.s12 j (widen (sampleWord positiveUp c.val)) (widen (sampleWord positiveGate c.val)) (sampleSigma c.val) inputA inputB (fun precision=>sigma_word rest precision c.val)
  rw [sample_silu_grad c.val] at write
  exact read_word (after_store t.r13 (execOriginal13 (witnessRest rest) 1572864 t.s12)
    "vsilu_backward" c.val _ write)

#axiomsClean gradientOriginal13

attribute [local irreducible] execOriginal14 in
theorem gradientOriginal14 (rest : Algebra Carrier) (t : TraceOriginal (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s14.mem "vto_copy_5" c.val).read .bf16=value16 (sampleWord positiveUp c.val) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s13.mem "vsilu_backward" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrA]
    exact gradientOriginal13 rest t c
  have write := scalarCellOriginal14 rest 1572864 t.s13 j (widen (sampleWord positiveUp c.val)) inputA
  rw [sample_narrow c.val positiveUp (Or.inr rfl)] at write
  exact read_word (after_store t.r14 (execOriginal14 (witnessRest rest) 1572864 t.s13)
    "vto_copy_5" c.val _ write)

#axiomsClean gradientOriginal14

end
end VeriTile.Triton.FP.MLPBackwardDX
