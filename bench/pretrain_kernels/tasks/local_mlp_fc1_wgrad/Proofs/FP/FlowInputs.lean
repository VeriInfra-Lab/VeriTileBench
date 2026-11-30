import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.TraceOriginal
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.TraceCandidate
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.GateProjection
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Relations0
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Relations1
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Relations2
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Relations3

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

theorem packed_projection_index (i delta : Nat) (bound : i<1572864) :
    i/786432%2*1572864+i/6144%128*12288+i%6144+delta =
      (i/6144)*12288+(i%6144+delta) := by
  have batches : i/786432<2 := by omega
  have quotient : (i/6144)/128=i/786432 := by rw [Nat.div_div_eq_div_mul]
  rw [Nat.mod_eq_of_lt batches, ← quotient]
  omega

theorem packed_reindex (i : Nat) (bound : i<3145728) :
    (i/1572864)%2*1572864+(i/12288)%128*12288+i%12288=i := by
  have batches : i/1572864<2 := by omega
  have quotient : (i/12288)/128=i/1572864 := by rw [Nat.div_div_eq_div_mul]
  rw [Nat.mod_eq_of_lt batches, ← quotient]
  omega

theorem sameWord0 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 12582912) :
      left.s0.mem "vmul" out.val=right.s0.mem "candidate_vmul" out.val := by
  have le0 : left.s0=(execOriginal0 rest 12582912 initial).val :=
    Option.some.inj (left.r0.symm.trans (execOriginal0 rest 12582912 initial).property)
  have ri0 : right.s0=(execCandidate0 rest 12582912 initial).val :=
    Option.some.inj (right.r0.symm.trans (execCandidate0 rest 12582912 initial).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vmul" out.val) le0
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vmul" out.val) ri0
  refine lb.trans ((sameStage0 rest 12582912 initial initial ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    let r : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    change initial.mem "parameter0" l = initial.mem "parameter0" r
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : initial.mem "parameter0" l = initial.mem "parameter0" r := by rw [matchOff]
    have leftFrame : initial.mem "parameter0" l=initial.mem "parameter0" l := rfl
    have rightFrame : initial.mem "parameter0" r=initial.mem "parameter0" r := rfl
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord0

theorem sameWord1 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 12582912) :
      left.s1.mem "vmul_1" out.val=right.s1.mem "candidate_vmul_1" out.val := by
  have le1 : left.s1=(execOriginal1 rest 12582912 left.s0).val :=
    Option.some.inj (left.r1.symm.trans (execOriginal1 rest 12582912 left.s0).property)
  have ri1 : right.s1=(execCandidate1 rest 12582912 right.s0).val :=
    Option.some.inj (right.r1.symm.trans (execCandidate1 rest 12582912 right.s0).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vmul_1" out.val) le1
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_1" out.val) ri1
  refine lb.trans ((sameStage1 rest 12582912 left.s0 right.s0 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    let r : Nat := ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))
    change left.s0.mem "parameter1" l = right.s0.mem "parameter1" r
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : initial.mem "parameter1" l = initial.mem "parameter1" r := by rw [matchOff]
    have leftFrame : left.s0.mem "parameter1" l=initial.mem "parameter1" l := (
      (frameRunOriginal0 rest initial left.s0 left.r0 "parameter1" l (Or.inl (by decide))))
    have rightFrame : right.s0.mem "parameter1" r=initial.mem "parameter1" r := (
      (frameRunCandidate0 rest initial right.s0 right.r0 "parameter1" r (Or.inl (by decide))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord1

theorem sameWord2 (rest : Algebra Carrier) (initial : State Carrier)
    (left : TraceOriginal rest initial) (right : TraceCandidate rest initial) (out : Fin 12582912) :
      left.s2.mem "vmul_2" out.val=right.s2.mem "candidate_vmul_2" out.val := by
  have le2 : left.s2=(execOriginal2 rest 12582912 left.s1).val :=
    Option.some.inj (left.r2.symm.trans (execOriginal2 rest 12582912 left.s1).property)
  have ri2 : right.s2=(execCandidate2 rest 12582912 right.s1).val :=
    Option.some.inj (right.r2.symm.trans (execCandidate2 rest 12582912 right.s1).property)
  have lb := congrArg (fun s : State Carrier=>s.mem "vmul_2" out.val) le2
  have rb := congrArg (fun s : State Carrier=>s.mem "candidate_vmul_2" out.val) ri2
  refine lb.trans ((sameStage2 rest 12582912 left.s1 right.s1 ?_ out).trans rb.symm)
  · intro i
    have hi:=i.isLt
    let l : Nat := ((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))
    let r : Nat := ((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))
    change left.s1.mem "parameter2" l = right.s1.mem "parameter2" r
    have matchOff : r=l := by simp only [l,r] <;> omega
    have proof : initial.mem "parameter2" l = initial.mem "parameter2" r := by rw [matchOff]
    have leftFrame : left.s1.mem "parameter2" l=initial.mem "parameter2" l := (
      (frameRunOriginal1 rest left.s0 left.s1 left.r1 "parameter2" l (Or.inl (by decide))).trans (
      (frameRunOriginal0 rest initial left.s0 left.r0 "parameter2" l (Or.inl (by decide)))))
    have rightFrame : right.s1.mem "parameter2" r=initial.mem "parameter2" r := (
      (frameRunCandidate1 rest right.s0 right.s1 right.r1 "parameter2" r (Or.inl (by decide))).trans (
      (frameRunCandidate0 rest initial right.s0 right.r0 "parameter2" r (Or.inl (by decide)))))
    exact leftFrame.trans (proof.trans rightFrame.symm)

#axiomsClean sameWord2

end
end VeriTile.Triton.FP.MLPBackwardFC1
