import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ForwardCandidate
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarCandidate1
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarCandidate2
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.ScalarCandidate3

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

attribute [local irreducible] execCandidate5 in
theorem gradientCandidate5 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s5.mem "candidate_vto_copy" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 1572864) + (((j.val / 6144) % 128) * 12288) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s4.mem "candidate_vmm" (((((j.val / 786432) % 2) * 1572864) + (((j.val / 6144) % 128) * 12288) + (j.val % 6144)))).read .bf16=value16 (sampleWord positiveGate c.val) := by
    rw [addrA]
    have observed := forwardCandidate4 rest t (⟨c.val,by omega⟩ : Fin 12288)
    simpa only [if_pos hc] using observed
  have write := scalarCellCandidate5 rest 1572864 t.s4 j (sampleWord positiveGate c.val) inputA
  exact read_word (after_store t.r5 (execCandidate5 (witnessRest rest) 1572864 t.s4)
    "candidate_vto_copy" c.val _ write)

#axiomsClean gradientCandidate5

attribute [local irreducible] execCandidate6 in
theorem gradientCandidate6 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s6.mem "candidate_vsilu" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s5.mem "candidate_vto_copy" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrA]
    exact gradientCandidate5 rest t c
  have write := scalarCellCandidate6 rest 1572864 t.s5 j (widen (sampleWord positiveGate c.val)) (sampleSigma c.val) inputA (fun precision=>sigma_word rest precision c.val)
  rw [sample_silu c.val] at write
  exact read_word (after_store t.r6 (execCandidate6 (witnessRest rest) 1572864 t.s5)
    "candidate_vsilu" c.val _ write)

#axiomsClean gradientCandidate6

attribute [local irreducible] execCandidate7 in
theorem gradientCandidate7 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s7.mem "candidate_vto_copy_1" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 1572864) + (((j.val / 6144) % 128) * 12288) + (j.val % 6144) + 6144)=(c.val+6144) := by dsimp [j]; omega
  have inputA :
      (t.s6.mem "candidate_vmm" (((((j.val / 786432) % 2) * 1572864) + (((j.val / 6144) % 128) * 12288) + (j.val % 6144) + 6144))).read .bf16=value16 (sampleWord positiveUp c.val) := by
    rw [addrA]
    rw [frameRunCandidate6 (witnessRest rest) t.s5 t.s6 t.r6
          "candidate_vmm" (c.val+6144) (Or.inl (by decide))]
    rw [frameRunCandidate5 (witnessRest rest) t.s4 t.s5 t.r5
          "candidate_vmm" (c.val+6144) (Or.inl (by decide))]
    have observed := forwardCandidate4 rest t (⟨c.val+6144,by omega⟩ : Fin 12288)
    simpa only [if_neg (show ¬ c.val+6144<6144 by omega),Nat.add_sub_cancel] using observed
  have write := scalarCellCandidate7 rest 1572864 t.s6 j (sampleWord positiveUp c.val) inputA
  exact read_word (after_store t.r7 (execCandidate7 (witnessRest rest) 1572864 t.s6)
    "candidate_vto_copy_1" c.val _ write)

#axiomsClean gradientCandidate7

attribute [local irreducible] execCandidate9 in
theorem gradientCandidate9 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s9.mem "candidate_vto_copy_3" c.val).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s8.mem "candidate_vmm_2" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .bf16=value16 (sampleWord positiveDY c.val) := by
    rw [addrA]
    exact forwardCandidate8 rest t c
  have write := scalarCellCandidate9 rest 1572864 t.s8 j (sampleWord positiveDY c.val) inputA
  exact read_word (after_store t.r9 (execCandidate9 (witnessRest rest) 1572864 t.s8)
    "candidate_vto_copy_3" c.val _ write)

#axiomsClean gradientCandidate9

attribute [local irreducible] execCandidate10 in
theorem gradientCandidate10 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s10.mem "candidate_vmul_4" c.val).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s9.mem "candidate_vto_copy_3" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
    rw [addrA]
    exact gradientCandidate9 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s9.mem "candidate_vsilu" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrB]
    rw [frameRunCandidate9 (witnessRest rest) t.s8 t.s9 t.r9
          "candidate_vsilu" c.val (Or.inl (by decide))]
    rw [frameRunCandidate8 (witnessRest rest) t.s7 t.s8 t.r8
          "candidate_vsilu" c.val (Or.inl (by decide))]
    rw [frameRunCandidate7 (witnessRest rest) t.s6 t.s7 t.r7
          "candidate_vsilu" c.val (Or.inl (by decide))]
    exact gradientCandidate6 rest t c
  have write := scalarCellCandidate10 rest 1572864 t.s9 j (widen (sampleWord positiveDY c.val)) (widen (sampleWord positiveGate c.val)) inputA inputB
  rw [sample_upstream_gate c.val] at write
  exact read_word (after_store t.r10 (execCandidate10 (witnessRest rest) 1572864 t.s9)
    "candidate_vmul_4" c.val _ write)

#axiomsClean gradientCandidate10

attribute [local irreducible] execCandidate11 in
theorem gradientCandidate11 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s11.mem "candidate_vmul_5" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s10.mem "candidate_vto_copy_3" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveDY c.val)) := by
    rw [addrA]
    rw [frameRunCandidate10 (witnessRest rest) t.s9 t.s10 t.r10
          "candidate_vto_copy_3" c.val (Or.inl (by decide))]
    exact gradientCandidate9 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s10.mem "candidate_vto_copy_1" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrB]
    rw [frameRunCandidate10 (witnessRest rest) t.s9 t.s10 t.r10
          "candidate_vto_copy_1" c.val (Or.inl (by decide))]
    rw [frameRunCandidate9 (witnessRest rest) t.s8 t.s9 t.r9
          "candidate_vto_copy_1" c.val (Or.inl (by decide))]
    rw [frameRunCandidate8 (witnessRest rest) t.s7 t.s8 t.r8
          "candidate_vto_copy_1" c.val (Or.inl (by decide))]
    exact gradientCandidate7 rest t c
  have write := scalarCellCandidate11 rest 1572864 t.s10 j (widen (sampleWord positiveDY c.val)) (widen (sampleWord positiveUp c.val)) inputA inputB
  rw [sample_upstream_up c.val] at write
  exact read_word (after_store t.r11 (execCandidate11 (witnessRest rest) 1572864 t.s10)
    "candidate_vmul_5" c.val _ write)

#axiomsClean gradientCandidate11

attribute [local irreducible] execCandidate12 in
theorem gradientCandidate12 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s12.mem "candidate_vto_copy_4" c.val).read .bf16=value16 (sampleWord positiveGate c.val) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s11.mem "candidate_vmul_4" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrA]
    rw [frameRunCandidate11 (witnessRest rest) t.s10 t.s11 t.r11
          "candidate_vmul_4" c.val (Or.inl (by decide))]
    exact gradientCandidate10 rest t c
  have write := scalarCellCandidate12 rest 1572864 t.s11 j (widen (sampleWord positiveGate c.val)) inputA
  rw [sample_narrow c.val positiveGate (Or.inl rfl)] at write
  exact read_word (after_store t.r12 (execCandidate12 (witnessRest rest) 1572864 t.s11)
    "candidate_vto_copy_4" c.val _ write)

#axiomsClean gradientCandidate12

attribute [local irreducible] execCandidate13 in
theorem gradientCandidate13 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s13.mem "candidate_vsilu_backward" c.val).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s12.mem "candidate_vmul_5" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrA]
    rw [frameRunCandidate12 (witnessRest rest) t.s11 t.s12 t.r12
          "candidate_vmul_5" c.val (Or.inl (by decide))]
    exact gradientCandidate11 rest t c
  have addrB : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputB :
      (t.s12.mem "candidate_vto_copy" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveGate c.val)) := by
    rw [addrB]
    rw [frameRunCandidate12 (witnessRest rest) t.s11 t.s12 t.r12
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate11 (witnessRest rest) t.s10 t.s11 t.r11
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate10 (witnessRest rest) t.s9 t.s10 t.r10
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate9 (witnessRest rest) t.s8 t.s9 t.r9
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate8 (witnessRest rest) t.s7 t.s8 t.r8
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate7 (witnessRest rest) t.s6 t.s7 t.r7
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    rw [frameRunCandidate6 (witnessRest rest) t.s5 t.s6 t.r6
          "candidate_vto_copy" c.val (Or.inl (by decide))]
    exact gradientCandidate5 rest t c
  have write := scalarCellCandidate13 rest 1572864 t.s12 j (widen (sampleWord positiveUp c.val)) (widen (sampleWord positiveGate c.val)) (sampleSigma c.val) inputA inputB (fun precision=>sigma_word rest precision c.val)
  rw [sample_silu_grad c.val] at write
  exact read_word (after_store t.r13 (execCandidate13 (witnessRest rest) 1572864 t.s12)
    "candidate_vsilu_backward" c.val _ write)

#axiomsClean gradientCandidate13

attribute [local irreducible] execCandidate14 in
theorem gradientCandidate14 (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (c : Fin 6144) :
    (t.s14.mem "candidate_vto_copy_5" c.val).read .bf16=value16 (sampleWord positiveUp c.val) := by
  have hc := c.isLt
  let j : Fin 1572864 := ⟨c.val,by omega⟩
  have addrA : ((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144))=c.val := by dsimp [j]; omega
  have inputA :
      (t.s13.mem "candidate_vsilu_backward" (((((j.val / 786432) % 2) * 786432) + (((j.val / 6144) % 128) * 6144) + (j.val % 6144)))).read .real=value32 (widen (sampleWord positiveUp c.val)) := by
    rw [addrA]
    exact gradientCandidate13 rest t c
  have write := scalarCellCandidate14 rest 1572864 t.s13 j (widen (sampleWord positiveUp c.val)) inputA
  rw [sample_narrow c.val positiveUp (Or.inr rfl)] at write
  exact read_word (after_store t.r14 (execCandidate14 (witnessRest rest) 1572864 t.s13)
    "candidate_vto_copy_5" c.val _ write)

#axiomsClean gradientCandidate14

end
end VeriTile.Triton.FP.MLPBackwardDX
