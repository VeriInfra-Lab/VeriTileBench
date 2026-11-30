import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.FlowInputs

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

theorem projectionWord3 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (row : Fin 256) (col : Fin 6144) :
      left.s3.mem "vmm" (row.val*6144+col.val)=
        right.s4.mem "candidate_vmm" (row.val*12288+(col.val+0)) := by
  have le3 : left.s3=(execOriginal3 rest 256 left.s2).val :=
    Option.some.inj (left.r3.symm.trans (execOriginal3 rest 256 left.s2).property)
  have ri3 : right.s3=(execCandidate3 rest 25165824 right.s2).val :=
    Option.some.inj (right.r3.symm.trans (execCandidate3 rest 25165824 right.s2).property)
  have ri4 : right.s4=(execCandidate4 rest 256 right.s3).val :=
    Option.some.inj (right.r4.symm.trans (execCandidate4 rest 256 right.s3).property)
  let selected : Fin 12288 := ⟨col.val+0,by have h:=col.isLt; omega⟩
  have computed :
      (execOriginal3 rest 256 left.s2).val.mem "vmm" (row.val*6144+col.val) =
        (execCandidate4 rest 256 right.s3).val.mem "candidate_vmm" (row.val*12288+selected.val) := by
    refine projection3 rest 256 left.s2 right.s3 row col selected ?_ ?_
    · intro lane
      let addr := (((((row.val*2048+lane.val)/262144)%2)*262144)+
        (((row.val*2048+lane.val)/2048)%128)*2048+(row.val*2048+lane.val)%2048)
      change (left.s2.mem "input0" addr).read .bf16=(right.s3.mem "input0" addr).read .bf16
      have a : left.s2.mem "input0" addr=initial.mem "input0" addr :=
         (
        (frameRunOriginal2 rest left.s1 left.s2 left.r2 "input0" addr (Or.inl (by decide))).trans (
        (frameRunOriginal1 rest left.s0 left.s1 left.r1 "input0" addr (Or.inl (by decide))).trans (
        (frameRunOriginal0 rest initial left.s0 left.r0 "input0" addr (Or.inl (by decide))))))
      have b : right.s3.mem "input0" addr=initial.mem "input0" addr :=
         (
        (frameRunCandidate3 rest right.s2 right.s3 right.r3 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate2 rest right.s1 right.s2 right.r2 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate1 rest right.s0 right.s1 right.r1 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate0 rest initial right.s0 right.r0 "input0" addr (Or.inl (by decide)))))))
      exact congrArg (Cell.read .bf16) (a.trans b.symm)
    · intro lane
      have hc:=col.isLt
      have hl:=lane.isLt
      have hs:=selected.isLt
      have leftIndex : col.val%6144*2048+lane.val%2048=col.val*2048+lane.val := by omega
      have rightIndex : selected.val%12288*2048+lane.val%2048=selected.val*2048+lane.val := by omega
      rw [leftIndex,rightIndex]
      let idx := col.val*2048+lane.val
      have within : idx<12582912 := by dsimp [idx]; omega
      have lo : left.s2.mem "vmul" idx=left.s0.mem "vmul" idx :=
         (
        (frameRunOriginal2 rest left.s1 left.s2 left.r2 "vmul" idx (Or.inl (by decide))).trans (
        (frameRunOriginal1 rest left.s0 left.s1 left.r1 "vmul" idx (Or.inl (by decide)))))
      have hi : right.s2.mem "candidate_vmul" idx=right.s0.mem "candidate_vmul" idx :=
         (
        (frameRunCandidate2 rest right.s1 right.s2 right.r2 "candidate_vmul" idx (Or.inl (by decide))).trans (
        (frameRunCandidate1 rest right.s0 right.s1 right.r1 "candidate_vmul" idx (Or.inl (by decide)))))
      have same := congrArg (Cell.read .bf16) (lo.trans ((sameWord0 rest initial left right ⟨idx,within⟩).trans hi.symm))
      have cat := concat_weight rest 25165824 right.s2 selected lane (by omega)
      have stored := congrArg (fun s : State Carrier=> (s.mem "candidate_vcat" (selected.val*2048+lane.val)).read .bf16) ri3
      have first : selected.val<6144 := by dsimp [selected]; omega
      simp only [if_pos first] at cat
      exact same.trans (stored.trans cat).symm
  have oldCell := congrArg (fun state : State Carrier => state.mem "vmm" (row.val*6144+col.val)) le3
  have newCell := congrArg (fun state : State Carrier => state.mem "candidate_vmm" (row.val*12288+selected.val)) ri4
  exact oldCell.trans (computed.trans newCell.symm)

#axiomsClean projectionWord3

theorem projectionWord4 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (row : Fin 256) (col : Fin 6144) :
      left.s4.mem "vmm_1" (row.val*6144+col.val)=
        right.s4.mem "candidate_vmm" (row.val*12288+(col.val+6144)) := by
  have le4 : left.s4=(execOriginal4 rest 256 left.s3).val :=
    Option.some.inj (left.r4.symm.trans (execOriginal4 rest 256 left.s3).property)
  have ri3 : right.s3=(execCandidate3 rest 25165824 right.s2).val :=
    Option.some.inj (right.r3.symm.trans (execCandidate3 rest 25165824 right.s2).property)
  have ri4 : right.s4=(execCandidate4 rest 256 right.s3).val :=
    Option.some.inj (right.r4.symm.trans (execCandidate4 rest 256 right.s3).property)
  let selected : Fin 12288 := ⟨col.val+6144,by have h:=col.isLt; omega⟩
  have computed :
      (execOriginal4 rest 256 left.s3).val.mem "vmm_1" (row.val*6144+col.val) =
        (execCandidate4 rest 256 right.s3).val.mem "candidate_vmm" (row.val*12288+selected.val) := by
    refine projection4 rest 256 left.s3 right.s3 row col selected ?_ ?_
    · intro lane
      let addr := (((((row.val*2048+lane.val)/262144)%2)*262144)+
        (((row.val*2048+lane.val)/2048)%128)*2048+(row.val*2048+lane.val)%2048)
      change (left.s3.mem "input0" addr).read .bf16=(right.s3.mem "input0" addr).read .bf16
      have a : left.s3.mem "input0" addr=initial.mem "input0" addr :=
         (
        (frameRunOriginal3 rest left.s2 left.s3 left.r3 "input0" addr (Or.inl (by decide))).trans (
        (frameRunOriginal2 rest left.s1 left.s2 left.r2 "input0" addr (Or.inl (by decide))).trans (
        (frameRunOriginal1 rest left.s0 left.s1 left.r1 "input0" addr (Or.inl (by decide))).trans (
        (frameRunOriginal0 rest initial left.s0 left.r0 "input0" addr (Or.inl (by decide)))))))
      have b : right.s3.mem "input0" addr=initial.mem "input0" addr :=
         (
        (frameRunCandidate3 rest right.s2 right.s3 right.r3 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate2 rest right.s1 right.s2 right.r2 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate1 rest right.s0 right.s1 right.r1 "input0" addr (Or.inl (by decide))).trans (
        (frameRunCandidate0 rest initial right.s0 right.r0 "input0" addr (Or.inl (by decide)))))))
      exact congrArg (Cell.read .bf16) (a.trans b.symm)
    · intro lane
      have hc:=col.isLt
      have hl:=lane.isLt
      have hs:=selected.isLt
      have leftIndex : col.val%6144*2048+lane.val%2048=col.val*2048+lane.val := by omega
      have rightIndex : selected.val%12288*2048+lane.val%2048=selected.val*2048+lane.val := by omega
      rw [leftIndex,rightIndex]
      let idx := col.val*2048+lane.val
      have within : idx<12582912 := by dsimp [idx]; omega
      have lo : left.s3.mem "vmul_1" idx=left.s1.mem "vmul_1" idx :=
         (
        (frameRunOriginal3 rest left.s2 left.s3 left.r3 "vmul_1" idx (Or.inl (by decide))).trans (
        (frameRunOriginal2 rest left.s1 left.s2 left.r2 "vmul_1" idx (Or.inl (by decide)))))
      have hi : right.s2.mem "candidate_vmul_1" idx=right.s1.mem "candidate_vmul_1" idx :=
         (
        (frameRunCandidate2 rest right.s1 right.s2 right.r2 "candidate_vmul_1" idx (Or.inl (by decide))))
      have same := congrArg (Cell.read .bf16) (lo.trans ((sameWord1 rest initial left right ⟨idx,within⟩).trans hi.symm))
      have cat := concat_weight rest 25165824 right.s2 selected lane (by omega)
      have stored := congrArg (fun s : State Carrier=> (s.mem "candidate_vcat" (selected.val*2048+lane.val)).read .bf16) ri3
      have notFirst : ¬selected.val<6144 := by dsimp [selected]; omega
      have slot : (selected.val-6144)*2048+lane.val=idx := by dsimp [selected,idx]; omega
      simp only [if_neg notFirst,slot] at cat
      exact same.trans (stored.trans cat).symm
  have oldCell := congrArg (fun state : State Carrier => state.mem "vmm_1" (row.val*6144+col.val)) le4
  have newCell := congrArg (fun state : State Carrier => state.mem "candidate_vmm" (row.val*12288+selected.val)) ri4
  exact oldCell.trans (computed.trans newCell.symm)

#axiomsClean projectionWord4

end
end VeriTile.Triton.FP.MLPBackwardFC1
