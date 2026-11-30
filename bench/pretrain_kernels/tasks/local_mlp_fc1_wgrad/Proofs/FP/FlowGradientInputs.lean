import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.FlowProjection

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option pp.maxSteps 8500

attribute [local irreducible] execOriginal0 execOriginal1 execOriginal2 execOriginal3 execOriginal4 execOriginal5 execOriginal6 execOriginal7 execOriginal8 execOriginal9 execOriginal10 execOriginal11 execOriginal12 execOriginal13 execCandidate0 execCandidate1 execCandidate2 execCandidate3 execCandidate4 execCandidate5 execCandidate6 execCandidate7 execCandidate8 execCandidate9 execCandidate10 execCandidate11 execCandidate12 execCandidate13 execCandidate14 execCandidate15 execCandidate16 execCandidate17

theorem sameWord5 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s5.mem "vto_copy" out.val=right.s5.mem "candidate_vto_copy" out.val := by
  have le5 : left.s5=(execOriginal5 rest 1572864 left.s4).val :=
    Option.some.inj (left.r5.symm.trans (execOriginal5 rest 1572864 left.s4).property)
  have ri5 : right.s5=(execCandidate5 rest 1572864 right.s4).val :=
    Option.some.inj (right.r5.symm.trans (execCandidate5 rest 1572864 right.s4).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vto_copy" out.val) le5
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy" out.val) ri5
  refine lb.trans ((sameStage5 rest 1572864 left.s4 right.s4 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144))
    change left.s4.mem "vmm" l = right.s4.mem "candidate_vmm" r
    let row : Fin 256 := ⟨i.val/6144,by omega⟩
    let col : Fin 6144 := ⟨i.val%6144,by omega⟩
    have lm : l=row.val*6144+col.val := by simp only [l,row,col] <;> omega
    have rm : r=row.val*12288+(col.val+0) := by
      simpa only [r,row,col,Nat.add_zero] using packed_projection_index i.val 0 hi
    have proof : left.s3.mem "vmm" l = right.s4.mem "candidate_vmm" r := by
      rw [lm,rm]
      exact projectionWord3 rest initial left right row col
    have leftFrame : left.s4.mem "vmm" l=left.s3.mem "vmm" l := (
      (frameRunOriginal4 rest left.s3 left.s4 left.r4 "vmm" l (Or.inl (by decide))))
    have rightFrame : right.s4.mem "candidate_vmm" r=right.s4.mem "candidate_vmm" r := rfl
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord5

theorem sameWord6 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s6.mem "vto_copy_1" out.val=right.s7.mem "candidate_vto_copy_1" out.val := by
  have le6 : left.s6=(execOriginal6 rest 1572864 left.s5).val :=
    Option.some.inj (left.r6.symm.trans (execOriginal6 rest 1572864 left.s5).property)
  have ri7 : right.s7=(execCandidate7 rest 1572864 right.s6).val :=
    Option.some.inj (right.r7.symm.trans (execCandidate7 rest 1572864 right.s6).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vto_copy_1" out.val) le6
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy_1" out.val) ri7
  refine lb.trans ((sameStage6 rest 1572864 left.s5 right.s6 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144)
    change left.s5.mem "vmm_1" l = right.s6.mem "candidate_vmm" r
    let row : Fin 256 := ⟨i.val/6144,by omega⟩
    let col : Fin 6144 := ⟨i.val%6144,by omega⟩
    have lm : l=row.val*6144+col.val := by simp only [l,row,col] <;> omega
    have rm : r=row.val*12288+(col.val+6144) := by
      simpa only [r,row,col,Nat.add_zero] using packed_projection_index i.val 6144 hi
    have proof : left.s4.mem "vmm_1" l = right.s4.mem "candidate_vmm" r := by
      rw [lm,rm]
      exact projectionWord4 rest initial left right row col
    have leftFrame : left.s5.mem "vmm_1" l=left.s4.mem "vmm_1" l := (
      (frameRunOriginal5 rest left.s4 left.s5 left.r5 "vmm_1" l (Or.inl (by decide))))
    have rightFrame : right.s6.mem "candidate_vmm" r=right.s4.mem "candidate_vmm" r := (
      (frameRunCandidate6 rest right.s5 right.s6 right.r6 "candidate_vmm" r (Or.inl (by decide))).trans (
      (frameRunCandidate5 rest right.s4 right.s5 right.r5 "candidate_vmm" r (Or.inl (by decide)))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord6

theorem sameWord7 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s7.mem "vmm_3" out.val=right.s8.mem "candidate_vmm_2" out.val := by
  refine sameStageRun7 rest 256 left.s6 right.s7
    left.s7 right.s8 left.r7 right.r8 ?_ ?_ out
  · intro i j
    have hi:=i.isLt
    have hj:=j.isLt
    let l : Nat := ((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048))
    let r : Nat := ((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048))
    change left.s6.mem "input1" l = right.s7.mem "input1" r
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : initial.mem "input1" l = initial.mem "input1" r := by rw [matchOff]
    have leftFrame : left.s6.mem "input1" l=initial.mem "input1" l := (
      (frameRunOriginal6 rest left.s5 left.s6 left.r6 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal5 rest left.s4 left.s5 left.r5 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal4 rest left.s3 left.s4 left.r4 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal3 rest left.s2 left.s3 left.r3 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal2 rest left.s1 left.s2 left.r2 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal1 rest left.s0 left.s1 left.r1 "input1" l (Or.inl (by decide))).trans (
      (frameRunOriginal0 rest initial left.s0 left.r0 "input1" l (Or.inl (by decide))))))))))
    have rightFrame : right.s7.mem "input1" r=initial.mem "input1" r := (
      (frameRunCandidate7 rest right.s6 right.s7 right.r7 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate6 rest right.s5 right.s6 right.r6 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate5 rest right.s4 right.s5 right.r5 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate4 rest right.s3 right.s4 right.r4 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate3 rest right.s2 right.s3 right.r3 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate2 rest right.s1 right.s2 right.r2 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate1 rest right.s0 right.s1 right.r1 "input1" r (Or.inl (by decide))).trans (
      (frameRunCandidate0 rest initial right.s0 right.r0 "input1" r (Or.inl (by decide)))))))))))
    exact leftFrame.trans (proof.trans rightFrame.symm)
  · intro i j
    have hi:=i.isLt
    have hj:=j.isLt
    let l : Nat := (((i.val % 2048) * 6144) + (j.val % 6144))
    let r : Nat := (((i.val % 2048) * 6144) + (j.val % 6144))
    change left.s6.mem "vmul_2" l = right.s7.mem "candidate_vmul_2" r
    have bounded : l<12582912 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s2.mem "vmul_2" l = right.s2.mem "candidate_vmul_2" r := by
      rw [matchOff]
      exact sameWord2 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s6.mem "vmul_2" l=left.s2.mem "vmul_2" l := (
      (frameRunOriginal6 rest left.s5 left.s6 left.r6 "vmul_2" l (Or.inl (by decide))).trans (
      (frameRunOriginal5 rest left.s4 left.s5 left.r5 "vmul_2" l (Or.inl (by decide))).trans (
      (frameRunOriginal4 rest left.s3 left.s4 left.r4 "vmul_2" l (Or.inl (by decide))).trans (
      (frameRunOriginal3 rest left.s2 left.s3 left.r3 "vmul_2" l (Or.inl (by decide)))))))
    have rightFrame : right.s7.mem "candidate_vmul_2" r=right.s2.mem "candidate_vmul_2" r := (
      (frameRunCandidate7 rest right.s6 right.s7 right.r7 "candidate_vmul_2" r (Or.inl (by decide))).trans (
      (frameRunCandidate6 rest right.s5 right.s6 right.r6 "candidate_vmul_2" r (Or.inl (by decide))).trans (
      (frameRunCandidate5 rest right.s4 right.s5 right.r5 "candidate_vmul_2" r (Or.inl (by decide))).trans (
      (frameRunCandidate4 rest right.s3 right.s4 right.r4 "candidate_vmul_2" r (Or.inl (by decide))).trans (
      (frameRunCandidate3 rest right.s2 right.s3 right.r3 "candidate_vmul_2" r (Or.inl (by decide))))))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord7

end
end VeriTile.Triton.FP.MLPBackwardFC1
