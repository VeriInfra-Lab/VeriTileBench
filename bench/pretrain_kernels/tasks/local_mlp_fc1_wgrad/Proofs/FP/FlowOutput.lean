import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.FlowIntermediate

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

theorem lowerGradient (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (row : Fin 6144) (col : Fin 2048) :
      left.s12.mem "vmm_4" (row.val*2048+col.val) =
        right.s16.mem "candidate_vmm_3" (row.val*2048+col.val) := by
  have le12 : left.s12=(execOriginal12 rest 6144 left.s11).val :=
    Option.some.inj (left.r12.symm.trans (execOriginal12 rest 6144 left.s11).property)
  have ri15 : right.s15=(execCandidate15 rest 3145728 right.s14).val :=
    Option.some.inj (right.r15.symm.trans (execCandidate15 rest 3145728 right.s14).property)
  have ri16 : right.s16=(execCandidate16 rest 12288 right.s15).val :=
    Option.some.inj (right.r16.symm.trans (execCandidate16 rest 12288 right.s15).property)
  let selected : Fin 12288 := ⟨row.val,by have hr:=row.isLt; omega⟩
  rw [le12,ri16]
  change (execOriginal12 rest 6144 left.s11).val.mem "vmm_4" (row.val*2048+col.val)=
    (execCandidate16 rest 12288 right.s15).val.mem "candidate_vmm_3" (selected.val*2048+col.val)
  apply gate_gradient_dot
  · intro tok
    have ht:=tok.isLt
    have hr:=row.isLt
    let a := tok.val*6144+row.val
    let b := tok.val*12288+selected.val
    have leftIndex : (a/786432)%2*786432+(a/6144)%128*6144+a%6144=a := by dsimp [a]; omega
    have lim : b<3145728 := by dsimp only [b,selected]; omega
    have rightIndex := packed_reindex b lim
    rw [leftIndex,rightIndex]
    have cap : a<1572864 := by dsimp [a]; omega
    have known := congrArg (Cell.read .bf16) (sameWord11 rest initial left right ⟨a,cap⟩)
    have cat := concat_gate rest 3145728 right.s14 tok row (by omega)
    have received := congrArg (fun s : State Carrier=> (s.mem "candidate_vcat_1" b).read .bf16) ri15
    exact known.trans (received.trans cat).symm
  · intro tok
    let addr := (((tok.val*2048+col.val)/262144)%2*262144+
      ((tok.val*2048+col.val)/2048)%128*2048+(tok.val*2048+col.val)%2048)
    change (left.s11.mem "input0" addr).read .bf16=(right.s15.mem "input0" addr).read .bf16
    have a : left.s11.mem "input0" addr=initial.mem "input0" addr :=
       (
      (frameRunOriginal11 rest left.s10 left.s11 left.r11 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal10 rest left.s9 left.s10 left.r10 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal9 rest left.s8 left.s9 left.r9 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal8 rest left.s7 left.s8 left.r8 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal7 rest left.s6 left.s7 left.r7 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal6 rest left.s5 left.s6 left.r6 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal5 rest left.s4 left.s5 left.r5 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal4 rest left.s3 left.s4 left.r4 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal3 rest left.s2 left.s3 left.r3 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal2 rest left.s1 left.s2 left.r2 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal1 rest left.s0 left.s1 left.r1 "input0" addr (Or.inl (by decide))).trans (
      (frameRunOriginal0 rest initial left.s0 left.r0 "input0" addr (Or.inl (by decide)))))))))))))))
    have b : right.s15.mem "input0" addr=initial.mem "input0" addr :=
       (
      (frameRunCandidate15 rest right.s14 right.s15 right.r15 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate14 rest right.s13 right.s14 right.r14 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate13 rest right.s12 right.s13 right.r13 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate12 rest right.s11 right.s12 right.r12 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate11 rest right.s10 right.s11 right.r11 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate10 rest right.s9 right.s10 right.r10 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate9 rest right.s8 right.s9 right.r9 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate8 rest right.s7 right.s8 right.r8 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate7 rest right.s6 right.s7 right.r7 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate6 rest right.s5 right.s6 right.r6 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate5 rest right.s4 right.s5 right.r5 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate4 rest right.s3 right.s4 right.r4 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate3 rest right.s2 right.s3 right.r3 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate2 rest right.s1 right.s2 right.r2 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate1 rest right.s0 right.s1 right.r1 "input0" addr (Or.inl (by decide))).trans (
      (frameRunCandidate0 rest initial right.s0 right.r0 "input0" addr (Or.inl (by decide)))))))))))))))))))
    exact congrArg (Cell.read .bf16) (a.trans b.symm)

#axiomsClean lowerGradient

theorem sameWord13 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 12582912) :
      left.s13.mem "out" out.val=right.s17.mem "out" out.val := by
  have le13 : left.s13=(execOriginal13 rest 12582912 left.s12).val :=
    Option.some.inj (left.r13.symm.trans (execOriginal13 rest 12582912 left.s12).property)
  have ri17 : right.s17=(execCandidate17 rest 12582912 right.s16).val :=
    Option.some.inj (right.r17.symm.trans (execCandidate17 rest 12582912 right.s16).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "out" out.val) le13
  have rb := congrArg (fun s : State Carrier=>s.mem "out" out.val) ri17
  refine lb.trans ((sameStage13 rest 12582912 left.s12 right.s16 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    let r : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    change left.s12.mem "vmm_4" l = right.s16.mem "candidate_vmm_3" r
    let row : Fin 6144 := ⟨i.val/2048,by omega⟩
    let col : Fin 2048 := ⟨i.val%2048,by omega⟩
    have lm : l=row.val*2048+col.val := by simp only [l,row,col] <;> omega
    have rm : r=row.val*2048+col.val := by simp only [r,row,col] <;> omega
    have proof : left.s12.mem "vmm_4" l = right.s16.mem "candidate_vmm_3" r := by
      rw [lm,rm]
      exact lowerGradient rest initial left right row col
    have leftFrame : left.s12.mem "vmm_4" l=left.s12.mem "vmm_4" l := rfl
    have rightFrame : right.s16.mem "candidate_vmm_3" r=right.s16.mem "candidate_vmm_3" r := rfl
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord13

theorem trace_outputs (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (focus : Fin 12582912) :
    left.s13.mem "out" focus.val=right.s17.mem "out" focus.val :=
  sameWord13 rest initial left right focus

#axiomsClean trace_outputs

end
end VeriTile.Triton.FP.MLPBackwardFC1
