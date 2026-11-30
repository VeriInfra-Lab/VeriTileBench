import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MomentumPrefixSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumPrefix

open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option pp.maxSteps 2100

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages
attribute [local irreducible] FirstMomentum.originalCode FirstMomentum.scatterCode FirstMomentum.candidateCode
  SecondMomentum.originalCode SecondMomentum.candidateCode
attribute [local irreducible] FirstMomentum.runOriginal FirstMomentum.runCandidate
  FirstMomentum.runScatter SecondMomentum.runOriginal SecondMomentum.runCandidate

private theorem first_batch_reads {α : Type} [Inhabited α] (M : Algebra α)
    (s t o0 o1 o2 c0 c1 : State α)
    (l0 : o0 = (FirstMomentum.runOriginal M 32768 s).val)
    (l1 : o1 = (FirstMomentum.runScatter M 131072 o0).val)
    (l2 : o2 = (SecondMomentum.runOriginal M 32768 o1).val)
    (r0 : c0 = (FirstMomentum.runCandidate M 131072 t).val)
    (r1 : c1 = (SecondMomentum.runCandidate M 131072 c0).val)
    (sameInput : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (copyCast : ∀ (p : Option ComputeDType) (x : α), M.cast p .bf16 .bf16 x = x)
    (i : Nat) (inside : i < 32768) :
    o2.mem "vlerp_1" i = c1.mem "candidate_vlerp_1" i := by
  have insideAll : i < 131072 := by omega
  have preserved : o1.mem "input0" i = c0.mem "input0" i := calc
    _ = (FirstMomentum.runScatter M 131072 o0).val.mem "input0" i :=
      congrArg (fun u : State α => u.mem "input0" i) l1
    _ = o0.mem "input0" i := FirstMomentum.scatter_frame M 131072 o0 "input0" i (Or.inl (by decide))
    _ = (FirstMomentum.runOriginal M 32768 s).val.mem "input0" i :=
      congrArg (fun u : State α => u.mem "input0" i) l0
    _ = s.mem "input0" i := FirstMomentum.frameOriginal M 32768 s "input0" i (Or.inl (by decide))
    _ = t.mem "input0" i := sameInput i insideAll
    _ = (FirstMomentum.runCandidate M 131072 t).val.mem "input0" i :=
      (FirstMomentum.frameCandidate M 131072 t "input0" i (Or.inl (by decide))).symm
    _ = _ := congrArg (fun u : State α => u.mem "input0" i) r0.symm
  have agree : o0.mem "vlerp" i = c0.mem "candidate_vlerp" i := calc
    _ = (FirstMomentum.runOriginal M 32768 s).val.mem "vlerp" i :=
      congrArg (fun u : State α => u.mem "vlerp" i) l0
    _ = (FirstMomentum.runCandidate M 131072 t).val.mem "candidate_vlerp" i :=
      FirstMomentum.first_batch_agrees M s t 32768 131072 i (Nat.le_refl _) (Nat.le_refl _)
        inside insideAll (sameInput i insideAll)
    _ = _ := congrArg (fun u : State α => u.mem "candidate_vlerp" i) r0.symm
  have copied : o1.mem "vselect_scatter" i = Cell.mk .bf16 ((o0.mem "vlerp" i).read .bf16) :=
    (congrArg (fun u : State α => u.mem "vselect_scatter" i) l1).trans
      (FirstMomentum.scatter_copy M 131072 o0 i insideAll inside copyCast)
  have momentum : (o1.mem "vselect_scatter" i).read .bf16 =
      (c0.mem "candidate_vlerp" i).read .bf16 := by
    rw [copied, Cell.read_same, agree]
  have next := SecondMomentum.first_batch_agrees M o1 c0 32768 131072 i
    (Nat.le_refl _) (Nat.le_refl _) inside insideAll preserved momentum
  exact (congrArg (fun u : State α => u.mem "vlerp_1" i) l2).trans
    (next.trans (congrArg (fun u : State α => u.mem "candidate_vlerp_1" i) r1.symm))

#axiomsClean first_batch_reads

theorem first_batch {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (s t : State α) (input : 131072 ≤ bounds "input0")
    (originalFirst : 32768 ≤ bounds "vlerp")
    (originalScatter : 131072 ≤ bounds "vselect_scatter")
    (originalSecond : 32768 ≤ bounds "vlerp_1")
    (candidateFirst : 131072 ≤ bounds "candidate_vlerp")
    (candidateSecond : 131072 ≤ bounds "candidate_vlerp_1")
    (sameInput : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (copyCast : ∀ (p : Option ComputeDType) (x : α), M.cast p .bf16 .bf16 x = x) :
    ∃ left right : State α,
      Trace M bounds (StageSources.originalStages.take 3).flatten s left ∧
      Trace M bounds (StageSources.candidateStages.take 2).flatten t right ∧
      ∀ i < 32768, left.mem "vlerp_1" i = right.mem "candidate_vlerp_1" i := by
  let o0 := FirstMomentum.runOriginal M 32768 s
  let o1 := FirstMomentum.runScatter M 131072 o0.val
  let o2 := SecondMomentum.runOriginal M 32768 o1.val
  let c0 := FirstMomentum.runCandidate M 131072 t
  let c1 := SecondMomentum.runCandidate M 131072 c0.val
  have inputSmall : 32768 ≤ bounds "input0" := by omega
  have scatterSmall : 32768 ≤ bounds "vselect_scatter" := by omega
  have a : Trace M bounds (FirstMomentum.originalCode 32768).surfaceBody s o0.val :=
    ⟨o0.property, FirstMomentum.safeOriginal M 32768 s bounds (Nat.le_refl _) inputSmall originalFirst⟩
  have b : Trace M bounds (FirstMomentum.scatterCode 131072).surfaceBody o0.val o1.val :=
    ⟨o1.property, FirstMomentum.scatter_safe M 131072 o0.val bounds originalFirst originalScatter⟩
  have c : Trace M bounds (SecondMomentum.originalCode 32768).surfaceBody o1.val o2.val :=
    ⟨o2.property, SecondMomentum.safeOriginal M 32768 o1.val bounds (Nat.le_refl _) inputSmall scatterSmall originalSecond⟩
  have d : Trace M bounds (FirstMomentum.candidateCode 131072).surfaceBody t c0.val :=
    ⟨c0.property, FirstMomentum.safeCandidate M 131072 t bounds (Nat.le_refl _) input candidateFirst⟩
  have e : Trace M bounds (SecondMomentum.candidateCode 131072).surfaceBody c0.val c1.val :=
    ⟨c1.property, SecondMomentum.safeCandidate M 131072 c0.val bounds (Nat.le_refl _) input candidateFirst candidateSecond⟩
  have traceOriginal : Trace M bounds (StageSources.originalStages.take 3).flatten s o2.val :=
    Eq.mp (congrArg (fun code => Trace M bounds code s o2.val) original_code.symm) (a.concat (b.concat c))
  have traceCandidate : Trace M bounds (StageSources.candidateStages.take 2).flatten t c1.val :=
    Eq.mp (congrArg (fun code => Trace M bounds code t c1.val) candidate_code.symm) (d.concat e)
  exact ⟨o2.val, c1.val, traceOriginal, traceCandidate,
    first_batch_reads M s t o0.val o1.val o2.val c0.val c1.val rfl rfl rfl rfl rfl sameInput copyCast⟩

#axiomsClean first_batch

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumPrefix
