import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.TraceOriginal
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.TraceCandidate
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.Projection
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.Relations0
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.Relations1
import bench.pretrain_kernels.tasks.local_mlp_fwd.Proofs.FP.Relations2

namespace VeriTile.Triton.FP.MLPConcatFwd
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem executedOriginal (rest : Algebra Carrier) (initial : State Carrier) (t : TraceOriginal rest initial) :
    (t.s0=(execOriginal0 rest 12582912 initial).val) ∧
    (t.s1=(execOriginal1 rest 12582912 t.s0).val) ∧
    (t.s2=(execOriginal2 rest 12582912 t.s1).val) ∧
    (t.s3=(execOriginal3 rest 256 t.s2).val) ∧
    (t.s4=(execOriginal4 rest 256 t.s3).val) ∧
    (t.s5=(execOriginal5 rest 1572864 t.s4).val) ∧
    (t.s6=(execOriginal6 rest 1572864 t.s5).val) ∧
    (t.s7=(execOriginal7 rest 1572864 t.s6).val) ∧
    (t.s8=(execOriginal8 rest 1572864 t.s7).val) ∧
    (t.s9=(execOriginal9 rest 1572864 t.s8).val) ∧
    (t.s10=(execOriginal10 rest 256 t.s9).val) ∧
    (t.s11=(execOriginal11 rest 524288 t.s10).val) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact Option.some.inj (t.r0.symm.trans (execOriginal0 rest 12582912 initial).property)
  · exact Option.some.inj (t.r1.symm.trans (execOriginal1 rest 12582912 t.s0).property)
  · exact Option.some.inj (t.r2.symm.trans (execOriginal2 rest 12582912 t.s1).property)
  · exact Option.some.inj (t.r3.symm.trans (execOriginal3 rest 256 t.s2).property)
  · exact Option.some.inj (t.r4.symm.trans (execOriginal4 rest 256 t.s3).property)
  · exact Option.some.inj (t.r5.symm.trans (execOriginal5 rest 1572864 t.s4).property)
  · exact Option.some.inj (t.r6.symm.trans (execOriginal6 rest 1572864 t.s5).property)
  · exact Option.some.inj (t.r7.symm.trans (execOriginal7 rest 1572864 t.s6).property)
  · exact Option.some.inj (t.r8.symm.trans (execOriginal8 rest 1572864 t.s7).property)
  · exact Option.some.inj (t.r9.symm.trans (execOriginal9 rest 1572864 t.s8).property)
  · exact Option.some.inj (t.r10.symm.trans (execOriginal10 rest 256 t.s9).property)
  · exact Option.some.inj (t.r11.symm.trans (execOriginal11 rest 524288 t.s10).property)

theorem executedCandidate (rest : Algebra Carrier) (initial : State Carrier) (t : TraceCandidate rest initial) :
    (t.s0=(execCandidate0 rest 12582912 initial).val) ∧
    (t.s1=(execCandidate1 rest 12582912 t.s0).val) ∧
    (t.s2=(execCandidate2 rest 12582912 t.s1).val) ∧
    (t.s3=(execCandidate3 rest 25165824 t.s2).val) ∧
    (t.s4=(execCandidate4 rest 256 t.s3).val) ∧
    (t.s5=(execCandidate5 rest 1572864 t.s4).val) ∧
    (t.s6=(execCandidate6 rest 1572864 t.s5).val) ∧
    (t.s7=(execCandidate7 rest 1572864 t.s6).val) ∧
    (t.s8=(execCandidate8 rest 1572864 t.s7).val) ∧
    (t.s9=(execCandidate9 rest 1572864 t.s8).val) ∧
    (t.s10=(execCandidate10 rest 256 t.s9).val) ∧
    (t.s11=(execCandidate11 rest 524288 t.s10).val) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact Option.some.inj (t.r0.symm.trans (execCandidate0 rest 12582912 initial).property)
  · exact Option.some.inj (t.r1.symm.trans (execCandidate1 rest 12582912 t.s0).property)
  · exact Option.some.inj (t.r2.symm.trans (execCandidate2 rest 12582912 t.s1).property)
  · exact Option.some.inj (t.r3.symm.trans (execCandidate3 rest 25165824 t.s2).property)
  · exact Option.some.inj (t.r4.symm.trans (execCandidate4 rest 256 t.s3).property)
  · exact Option.some.inj (t.r5.symm.trans (execCandidate5 rest 1572864 t.s4).property)
  · exact Option.some.inj (t.r6.symm.trans (execCandidate6 rest 1572864 t.s5).property)
  · exact Option.some.inj (t.r7.symm.trans (execCandidate7 rest 1572864 t.s6).property)
  · exact Option.some.inj (t.r8.symm.trans (execCandidate8 rest 1572864 t.s7).property)
  · exact Option.some.inj (t.r9.symm.trans (execCandidate9 rest 1572864 t.s8).property)
  · exact Option.some.inj (t.r10.symm.trans (execCandidate10 rest 256 t.s9).property)
  · exact Option.some.inj (t.r11.symm.trans (execCandidate11 rest 524288 t.s10).property)


theorem trace_outputs (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (focus : Fin 524288) :
    left.s11.mem "out" focus.val=right.s11.mem "out" focus.val := by
  obtain ⟨le0,le1,le2,le3,le4,le5,le6,le7,le8,le9,le10,le11⟩ := executedOriginal rest initial left
  obtain ⟨ri0,ri1,ri2,ri3,ri4,ri5,ri6,ri7,ri8,ri9,ri10,ri11⟩ := executedCandidate rest initial right
  have sameWord0 (out : Fin 12582912) :
      left.s0.mem "vmul" out.val=right.s0.mem "candidate_vmul" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vmul" out.val) le0
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vmul" out.val) ri0
    refine before.trans (Eq.trans (sameStage0 rest 12582912 initial initial ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rfl
  have sameWord1 (out : Fin 12582912) :
      left.s1.mem "vmul_1" out.val=right.s1.mem "candidate_vmul_1" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vmul_1" out.val) le1
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_1" out.val) ri1
    refine before.trans (Eq.trans (sameStage1 rest 12582912 left.s0 right.s0 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rw [frameRunOriginal0 rest initial left.s0 left.r0 "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))) (Or.inl (by decide)),
        frameRunCandidate0 rest initial right.s0 right.r0 "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))) (Or.inl (by decide))]
      try rfl
  have sameWord2 (out : Fin 12582912) :
      left.s2.mem "vmul_2" out.val=right.s2.mem "candidate_vmul_2" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vmul_2" out.val) le2
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_2" out.val) ri2
    refine before.trans (Eq.trans (sameStage2 rest 12582912 left.s1 right.s1 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rw [frameRunOriginal1 rest left.s0 left.s1 left.r1 "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal0 rest initial left.s0 left.r0 "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate1 rest right.s0 right.s1 right.r1 "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate0 rest initial right.s0 right.r0 "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide))]
      try rfl
  have projectionWord3 (row : Fin 256) (col : Fin 6144) :
      left.s3.mem "vmm" (row.val*6144+col.val)=
        right.s4.mem "candidate_vmm" (row.val*12288+(col.val+0)) := by
    let c' : Fin 12288 := ⟨col.val+0,by have h:=col.isLt; omega⟩
    have valid : col.val<6144 := col.isLt
    change left.s3.mem "vmm" (row.val*6144+col.val)=
      right.s4.mem "candidate_vmm" (row.val*12288+c'.val)
    rw [le3,ri4]
    apply projection3 rest 256 _ _ row col c'
    · intro lane
      rw [frameRunOriginal2 rest left.s1 left.s2 left.r2 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunOriginal1 rest left.s0 left.s1 left.r1 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunOriginal0 rest initial left.s0 left.r0 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate3 rest right.s2 right.s3 right.r3 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate2 rest right.s1 right.s2 right.r2 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate1 rest right.s0 right.s1 right.r1 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate0 rest initial right.s0 right.r0 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide))]
      try rfl
    · intro lane
      have laneBound := lane.isLt
      have columnBound := c'.isLt
      have originalIndex : ((((col.val % 6144) * 2048) + (lane.val % 2048)))=col.val*2048+lane.val := by omega
      have candidateIndex : ((((c'.val % 12288) * 2048) + (lane.val % 2048)))=c'.val*2048+lane.val := by omega
      rw [originalIndex,candidateIndex,ri3]
      rw [concat_weight rest 25165824 _ c' lane (by omega)]
      have half : c'.val<6144 := by exact valid
      rw [if_pos half]
      change _ = (right.s2.mem "candidate_vmul" (col.val*2048+lane.val)).read .bf16
      rw [frameRunOriginal2 rest left.s1 left.s2 left.r2 "vmul" (col.val*2048+lane.val) (Or.inl (by decide)),
        frameRunOriginal1 rest left.s0 left.s1 left.r1 "vmul" (col.val*2048+lane.val) (Or.inl (by decide)),
        frameRunCandidate2 rest right.s1 right.s2 right.r2 "candidate_vmul" (col.val*2048+lane.val) (Or.inl (by decide)),
        frameRunCandidate1 rest right.s0 right.s1 right.r1 "candidate_vmul" (col.val*2048+lane.val) (Or.inl (by decide))]
      have aligned := sameWord0 ⟨col.val*2048+lane.val,by omega⟩
      exact congrArg (Cell.read .bf16) aligned
  have projectionWord4 (row : Fin 256) (col : Fin 6144) :
      left.s4.mem "vmm_1" (row.val*6144+col.val)=
        right.s4.mem "candidate_vmm" (row.val*12288+(col.val+6144)) := by
    let c' : Fin 12288 := ⟨col.val+6144,by have h:=col.isLt; omega⟩
    have valid : col.val<6144 := col.isLt
    change left.s4.mem "vmm_1" (row.val*6144+col.val)=
      right.s4.mem "candidate_vmm" (row.val*12288+c'.val)
    rw [le4,ri4]
    apply projection4 rest 256 _ _ row col c'
    · intro lane
      rw [frameRunOriginal3 rest left.s2 left.s3 left.r3 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunOriginal2 rest left.s1 left.s2 left.r2 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunOriginal1 rest left.s0 left.s1 left.r1 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunOriginal0 rest initial left.s0 left.r0 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate3 rest right.s2 right.s3 right.r3 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate2 rest right.s1 right.s2 right.r2 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate1 rest right.s0 right.s1 right.r1 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide)),
        frameRunCandidate0 rest initial right.s0 right.r0 "input0" (((((((row.val * 2048) + lane.val) / 262144) % 2) * 262144) + (((((row.val * 2048) + lane.val) / 2048) % 128) * 2048) + (((row.val * 2048) + lane.val) % 2048))) (Or.inl (by decide))]
      try rfl
    · intro lane
      have laneBound := lane.isLt
      have columnBound := c'.isLt
      have originalIndex : ((((col.val % 6144) * 2048) + (lane.val % 2048)))=col.val*2048+lane.val := by omega
      have candidateIndex : ((((c'.val % 12288) * 2048) + (lane.val % 2048)))=c'.val*2048+lane.val := by omega
      rw [originalIndex,candidateIndex,ri3]
      rw [concat_weight rest 25165824 _ c' lane (by omega)]
      have half : ¬c'.val<6144 := by change ¬col.val+6144<6144; omega
      have column : c'.val-6144=col.val := by change col.val+6144-6144=col.val; omega
      rw [if_neg half,column]
      rw [frameRunOriginal3 rest left.s2 left.s3 left.r3 "vmul_1" (col.val*2048+lane.val) (Or.inl (by decide)),
        frameRunOriginal2 rest left.s1 left.s2 left.r2 "vmul_1" (col.val*2048+lane.val) (Or.inl (by decide)),
        frameRunCandidate2 rest right.s1 right.s2 right.r2 "candidate_vmul_1" (col.val*2048+lane.val) (Or.inl (by decide))]
      have aligned := sameWord1 ⟨col.val*2048+lane.val,by omega⟩
      exact congrArg (Cell.read .bf16) aligned
  have sameWord5 (out : Fin 1572864) :
      left.s5.mem "vto_copy" out.val=right.s5.mem "candidate_vto_copy" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vto_copy" out.val) le5
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy" out.val) ri5
    refine before.trans (Eq.trans (sameStage5 rest 1572864 left.s4 right.s4 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rw [frameRunOriginal4 rest left.s3 left.s4 left.r4 "vmm" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))) (Or.inl (by decide))]
      let row : Fin 256 := ⟨(i.val/786432)%2*128+(i.val/6144)%128,by omega⟩
      let col : Fin 6144 := ⟨i.val%6144,Nat.mod_lt _ (by decide)⟩
      have rowValue : row.val=(i.val/786432)%2*128+(i.val/6144)%128 := rfl
      have colValue : col.val=i.val%6144 := rfl
      have a : (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=row.val*6144+col.val := by
        simp only [rowValue,colValue,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_zero]
      have b : (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144)))=row.val*12288+(col.val+0) := by
        simp only [rowValue,colValue,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_zero]
      rw [a,b]
      exact projectionWord3 row col
  have sameWord6 (out : Fin 1572864) :
      left.s6.mem "vsilu" out.val=right.s6.mem "candidate_vsilu" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vsilu" out.val) le6
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vsilu" out.val) ri6
    refine before.trans (Eq.trans (sameStage6 rest 1572864 left.s5 right.s5 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      exact sameWord5 ⟨((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)),by omega⟩
  have sameWord7 (out : Fin 1572864) :
      left.s7.mem "vto_copy_1" out.val=right.s7.mem "candidate_vto_copy_1" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vto_copy_1" out.val) le7
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy_1" out.val) ri7
    refine before.trans (Eq.trans (sameStage7 rest 1572864 left.s6 right.s6 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rw [frameRunOriginal6 rest left.s5 left.s6 left.r6 "vmm_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal5 rest left.s4 left.s5 left.r5 "vmm_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate6 rest right.s5 right.s6 right.r6 "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144)) (Or.inl (by decide)),
        frameRunCandidate5 rest right.s4 right.s5 right.r5 "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144)) (Or.inl (by decide))]
      let row : Fin 256 := ⟨(i.val/786432)%2*128+(i.val/6144)%128,by omega⟩
      let col : Fin 6144 := ⟨i.val%6144,Nat.mod_lt _ (by decide)⟩
      have rowValue : row.val=(i.val/786432)%2*128+(i.val/6144)%128 := rfl
      have colValue : col.val=i.val%6144 := rfl
      have a : (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=row.val*6144+col.val := by
        simp only [rowValue,colValue,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_zero]
      have b : (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144))=row.val*12288+(col.val+6144) := by
        simp only [rowValue,colValue,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_zero]
      rw [a,b]
      exact projectionWord4 row col
  have sameWord8 (out : Fin 1572864) :
      left.s8.mem "vmul_3" out.val=right.s8.mem "candidate_vmul_3" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vmul_3" out.val) le8
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_3" out.val) ri8
    refine before.trans (Eq.trans (sameStage8 rest 1572864 left.s7 right.s7 ?_  ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      rw [frameRunOriginal7 rest left.s6 left.s7 left.r7 "vsilu" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate7 rest right.s6 right.s7 right.r7 "candidate_vsilu" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))) (Or.inl (by decide))]
      exact sameWord6 ⟨((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)),by omega⟩
    · intro i
      have hi := i.isLt
      exact sameWord7 ⟨((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)),by omega⟩
  have sameWord9 (out : Fin 1572864) :
      left.s9.mem "vto_copy_2" out.val=right.s9.mem "candidate_vto_copy_2" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "vto_copy_2" out.val) le9
    have after := congrArg (fun s : State Carrier=>s.mem "candidate_vto_copy_2" out.val) ri9
    refine before.trans (Eq.trans (sameStage9 rest 1572864 left.s8 right.s8 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      exact sameWord8 ⟨((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)),by omega⟩
  have sameWord10 (out : Fin 524288) :
      left.s10.mem "vmm_2" out.val=right.s10.mem "candidate_vmm_1" out.val := by
    have equal0 (i : Fin 256) (j : Fin 6144) :
        left.s9.mem "vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144)))=right.s9.mem "candidate_vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144))) := by
      have hi := i.isLt
      have hj := j.isLt
      exact sameWord9 ⟨((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144)),by omega⟩
    have equal1 (i : Fin 6144) (j : Fin 2048) :
        left.s9.mem "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144)))=right.s9.mem "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) := by
      have hi := i.isLt
      have hj := j.isLt
      rw [frameRunOriginal9 rest left.s8 left.s9 left.r9 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal8 rest left.s7 left.s8 left.r8 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal7 rest left.s6 left.s7 left.r7 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal6 rest left.s5 left.s6 left.r6 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal5 rest left.s4 left.s5 left.r5 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal4 rest left.s3 left.s4 left.r4 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunOriginal3 rest left.s2 left.s3 left.r3 "vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate9 rest right.s8 right.s9 right.r9 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate8 rest right.s7 right.s8 right.r8 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate7 rest right.s6 right.s7 right.r7 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate6 rest right.s5 right.s6 right.r6 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate5 rest right.s4 right.s5 right.r5 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate4 rest right.s3 right.s4 right.r4 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide)),
        frameRunCandidate3 rest right.s2 right.s3 right.r3 "candidate_vmul_2" ((((j.val % 2048) * 6144) + (i.val % 6144))) (Or.inl (by decide))]
      exact sameWord2 ⟨(((j.val % 2048) * 6144) + (i.val % 6144)),by omega⟩
    let lane : Fin (256*2048) := ⟨out.val,by exact out.isLt⟩
    exact sameStageRun10 rest 256 left.s9 right.s9 left.s10 right.s10
      left.r10 right.r10 equal0 equal1 lane
  have sameWord11 (out : Fin 524288) :
      left.s11.mem "out" out.val=right.s11.mem "out" out.val := by
    have before := congrArg (fun s : State Carrier=>s.mem "out" out.val) le11
    have after := congrArg (fun s : State Carrier=>s.mem "out" out.val) ri11
    refine before.trans (Eq.trans (sameStage11 rest 524288 left.s10 right.s10 ?_ out) after.symm)
    · intro i
      have hi := i.isLt
      exact sameWord10 ⟨((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (i.val % 2048)),by omega⟩
  exact sameWord11 focus

#axiomsClean trace_outputs
end
end VeriTile.Triton.FP.MLPConcatFwd
