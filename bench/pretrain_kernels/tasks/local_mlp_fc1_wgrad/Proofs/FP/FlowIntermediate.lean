import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.FlowGradientInputs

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

theorem sameWord8 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s8.mem "vto_copy_3" out.val=right.s9.mem "candidate_vto_copy_3" out.val := by
  have le8 : left.s8=(execOriginal8 rest 1572864 left.s7).val :=
    Option.some.inj (left.r8.symm.trans (execOriginal8 rest 1572864 left.s7).property)
  have ri9 : right.s9=(execCandidate9 rest 1572864 right.s8).val :=
    Option.some.inj (right.r9.symm.trans (execCandidate9 rest 1572864 right.s8).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vto_copy_3" out.val) le8
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy_3" out.val) ri9
  refine lb.trans ((sameStage8 rest 1572864 left.s7 right.s8 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s7.mem "vmm_3" l = right.s8.mem "candidate_vmm_2" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s7.mem "vmm_3" l = right.s8.mem "candidate_vmm_2" r := by
      rw [matchOff]
      exact sameWord7 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s7.mem "vmm_3" l=left.s7.mem "vmm_3" l := rfl
    have rightFrame : right.s8.mem "candidate_vmm_2" r=right.s8.mem "candidate_vmm_2" r := rfl
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord8

theorem sameWord9 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s9.mem "vmul_4" out.val=right.s11.mem "candidate_vmul_5" out.val := by
  have le9 : left.s9=(execOriginal9 rest 1572864 left.s8).val :=
    Option.some.inj (left.r9.symm.trans (execOriginal9 rest 1572864 left.s8).property)
  have ri11 : right.s11=(execCandidate11 rest 1572864 right.s10).val :=
    Option.some.inj (right.r11.symm.trans (execCandidate11 rest 1572864 right.s10).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vmul_4" out.val) le9
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_5" out.val) ri11
  refine lb.trans ((sameStage9 rest 1572864 left.s8 right.s10 ?_ ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s8.mem "vto_copy_3" l = right.s10.mem "candidate_vto_copy_3" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s8.mem "vto_copy_3" l = right.s9.mem "candidate_vto_copy_3" r := by
      rw [matchOff]
      exact sameWord8 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s8.mem "vto_copy_3" l=left.s8.mem "vto_copy_3" l := rfl
    have rightFrame : right.s10.mem "candidate_vto_copy_3" r=right.s9.mem "candidate_vto_copy_3" r := (
      (frameRunCandidate10 rest right.s9 right.s10 right.r10 "candidate_vto_copy_3" r (Or.inl (by decide))))
    exact leftFrame.trans (proof.trans rightFrame.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s8.mem "vto_copy_1" l = right.s10.mem "candidate_vto_copy_1" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s6.mem "vto_copy_1" l = right.s7.mem "candidate_vto_copy_1" r := by
      rw [matchOff]
      exact sameWord6 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s8.mem "vto_copy_1" l=left.s6.mem "vto_copy_1" l := (
      (frameRunOriginal8 rest left.s7 left.s8 left.r8 "vto_copy_1" l (Or.inl (by decide))).trans (
      (frameRunOriginal7 rest left.s6 left.s7 left.r7 "vto_copy_1" l (Or.inl (by decide)))))
    have rightFrame : right.s10.mem "candidate_vto_copy_1" r=right.s7.mem "candidate_vto_copy_1" r := (
      (frameRunCandidate10 rest right.s9 right.s10 right.r10 "candidate_vto_copy_1" r (Or.inl (by decide))).trans (
      (frameRunCandidate9 rest right.s8 right.s9 right.r9 "candidate_vto_copy_1" r (Or.inl (by decide))).trans (
      (frameRunCandidate8 rest right.s7 right.s8 right.r8 "candidate_vto_copy_1" r (Or.inl (by decide))))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord9

theorem sameWord10 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s10.mem "vsilu_backward" out.val=right.s13.mem "candidate_vsilu_backward" out.val := by
  have le10 : left.s10=(execOriginal10 rest 1572864 left.s9).val :=
    Option.some.inj (left.r10.symm.trans (execOriginal10 rest 1572864 left.s9).property)
  have ri13 : right.s13=(execCandidate13 rest 1572864 right.s12).val :=
    Option.some.inj (right.r13.symm.trans (execCandidate13 rest 1572864 right.s12).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vsilu_backward" out.val) le10
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vsilu_backward" out.val) ri13
  refine lb.trans ((sameStage10 rest 1572864 left.s9 right.s12 ?_ ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s9.mem "vmul_4" l = right.s12.mem "candidate_vmul_5" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s9.mem "vmul_4" l = right.s11.mem "candidate_vmul_5" r := by
      rw [matchOff]
      exact sameWord9 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s9.mem "vmul_4" l=left.s9.mem "vmul_4" l := rfl
    have rightFrame : right.s12.mem "candidate_vmul_5" r=right.s11.mem "candidate_vmul_5" r := (
      (frameRunCandidate12 rest right.s11 right.s12 right.r12 "candidate_vmul_5" r (Or.inl (by decide))))
    exact leftFrame.trans (proof.trans rightFrame.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s9.mem "vto_copy" l = right.s12.mem "candidate_vto_copy" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s5.mem "vto_copy" l = right.s5.mem "candidate_vto_copy" r := by
      rw [matchOff]
      exact sameWord5 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s9.mem "vto_copy" l=left.s5.mem "vto_copy" l := (
      (frameRunOriginal9 rest left.s8 left.s9 left.r9 "vto_copy" l (Or.inl (by decide))).trans (
      (frameRunOriginal8 rest left.s7 left.s8 left.r8 "vto_copy" l (Or.inl (by decide))).trans (
      (frameRunOriginal7 rest left.s6 left.s7 left.r7 "vto_copy" l (Or.inl (by decide))).trans (
      (frameRunOriginal6 rest left.s5 left.s6 left.r6 "vto_copy" l (Or.inl (by decide)))))))
    have rightFrame : right.s12.mem "candidate_vto_copy" r=right.s5.mem "candidate_vto_copy" r := (
      (frameRunCandidate12 rest right.s11 right.s12 right.r12 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate11 rest right.s10 right.s11 right.r11 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate10 rest right.s9 right.s10 right.r10 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate9 rest right.s8 right.s9 right.r9 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate8 rest right.s7 right.s8 right.r8 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate7 rest right.s6 right.s7 right.r7 "candidate_vto_copy" r (Or.inl (by decide))).trans (
      (frameRunCandidate6 rest right.s5 right.s6 right.r6 "candidate_vto_copy" r (Or.inl (by decide))))))))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord10

theorem sameWord11 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 1572864) :
      left.s11.mem "vto_copy_4" out.val=right.s14.mem "candidate_vto_copy_5" out.val := by
  have le11 : left.s11=(execOriginal11 rest 1572864 left.s10).val :=
    Option.some.inj (left.r11.symm.trans (execOriginal11 rest 1572864 left.s10).property)
  have ri14 : right.s14=(execCandidate14 rest 1572864 right.s13).val :=
    Option.some.inj (right.r14.symm.trans (execCandidate14 rest 1572864 right.s13).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vto_copy_4" out.val) le11
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy_5" out.val) ri14
  refine lb.trans ((sameStage11 rest 1572864 left.s10 right.s13 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))
    change left.s10.mem "vsilu_backward" l = right.s13.mem "candidate_vsilu_backward" r
    have bounded : l<1572864 := by dsimp [l]; omega
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : left.s10.mem "vsilu_backward" l = right.s13.mem "candidate_vsilu_backward" r := by
      rw [matchOff]
      exact sameWord10 rest initial left right ⟨l,bounded⟩
    have leftFrame : left.s10.mem "vsilu_backward" l=left.s10.mem "vsilu_backward" l := rfl
    have rightFrame : right.s13.mem "candidate_vsilu_backward" r=right.s13.mem "candidate_vsilu_backward" r := rfl
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord11

end
end VeriTile.Triton.FP.MLPBackwardFC1
