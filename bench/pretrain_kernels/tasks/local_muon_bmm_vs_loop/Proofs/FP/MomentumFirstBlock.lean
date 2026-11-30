import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MomentumBlocksBase

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open LaterMomentum (previous next computed input)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 17000000

private theorem first_parts : (StageSources.originalStages.take 3).flatten = originalCode 0 := rfl

private theorem candidate_parts : (StageSources.candidateStages.take 2).flatten = candidateCode := rfl

private def firstCodeAt (small fullWidth : Nat) : List ComputeStmt :=
  (FirstMomentum.originalCode small).surfaceBody ++
    ((FirstMomentum.scatterCode fullWidth).surfaceBody ++ (SecondMomentum.originalCode small).surfaceBody)

private def firstWritesAt (small fullWidth : Nat) : List (RegionName × Nat) :=
  [("vlerp",small),("vselect_scatter",fullWidth),("vlerp_1",small)]

private def firstResultAt (M : Algebra Carrier) (small fullWidth : Nat) (s : State Carrier) : State Carrier :=
  let a := FirstMomentum.runOriginal M small s
  let b := FirstMomentum.runScatter M fullWidth a.val
  (SecondMomentum.runOriginal M small b.val).val

attribute [local irreducible] FirstMomentum.runOriginal FirstMomentum.runScatter SecondMomentum.runOriginal in
private theorem first_trace_at (M : Algebra Carrier) (limits : RegionName → Nat) (s : State Carrier)
    (small fullWidth : Nat) (smallFit : small ≤ 32768) (fullFit : fullWidth ≤ 131072)
    (gradients : 32768 ≤ limits "input0") (buffer : 32768 ≤ limits "vlerp")
    (scatter : fullWidth ≤ limits "vselect_scatter") (readScatter : 32768 ≤ limits "vselect_scatter")
    (out : small ≤ limits "vlerp_1")
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x) :
    Trace M limits (firstCodeAt small fullWidth) s (firstResultAt M small fullWidth s) ∧
    Frames (firstWritesAt small fullWidth) s (firstResultAt M small fullWidth s) ∧
    ∀ i : Fin fullWidth, 32768 ≤ i.val →
      ((firstResultAt M small fullWidth s).mem "vselect_scatter" i.val).read .bf16 = zeroWord M := by
  let a := FirstMomentum.runOriginal M small s
  let b := FirstMomentum.runScatter M fullWidth a.val
  let c := SecondMomentum.runOriginal M small b.val
  have traceA : Trace M limits (FirstMomentum.originalCode small).surfaceBody s a.val :=
    ⟨a.property,FirstMomentum.safeOriginal M small s limits smallFit gradients (smallFit.trans buffer)⟩
  have traceB : Trace M limits (FirstMomentum.scatterCode fullWidth).surfaceBody a.val b.val :=
    ⟨b.property,FirstMomentum.scatter_safe M fullWidth a.val limits buffer scatter⟩
  have traceC : Trace M limits (SecondMomentum.originalCode small).surfaceBody b.val c.val :=
    ⟨c.property,SecondMomentum.safeOriginal M small b.val limits smallFit gradients readScatter out⟩
  refine ⟨traceA.concat (traceB.concat traceC),?_,?_⟩
  · intro region i outside
    exact (SecondMomentum.frameOriginal M small b.val region i (outside ("vlerp_1",small)
      (by simp [firstWritesAt]))).trans
      ((FirstMomentum.scatter_frame M fullWidth a.val region i (outside ("vselect_scatter",fullWidth)
        (by simp [firstWritesAt]))).trans
        (FirstMomentum.frameOriginal M small s region i (outside ("vlerp",small) (by simp [firstWritesAt]))))
  · intro i later
    change (c.val.mem "vselect_scatter" i.val).read .bf16 = _
    rw [SecondMomentum.frameOriginal M small b.val "vselect_scatter" i.val
      (Or.inl (by decide : ("vselect_scatter" : RegionName) ≠ "vlerp_1"))]
    exact FirstMomentum.scatter_initial_other M fullWidth a.val i.val i.isLt fullFit later copyCast

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages
  firstResultAt candidateResultAt in
theorem first_group (M : Algebra Carrier) (limits : RegionName → Nat) (s t : State Carrier)
    (fit : Bounds limits 0) (stored : 131072 ≤ limits "candidate_vlerp")
    (ready : 131072 ≤ limits "candidate_vlerp_1")
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i) :
    LaterGroupOutcome M limits 0 s t 32768 131072 (originalCode 0) (originalWrites 0) := by
  unfold LaterGroupOutcome
  let u := firstResultAt M 32768 131072 s
  obtain ⟨traceOld,frameOld,futureZero⟩ := first_trace_at M limits s 32768 131072 (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_trans (by decide) fit.gradientFits) fit.computedFits fit.nextFits
    (Nat.le_trans (by decide) fit.nextFits) fit.inputFits copyCast
  have body : firstCodeAt 32768 131072 = originalCode 0 :=
    congrArg₂ List.append FirstMomentum.original_source
      (congrArg₂ List.append FirstMomentum.scatter_source SecondMomentum.original_source)
  have checked : Trace M limits (originalCode 0) s u :=
    Eq.mp (congrArg (fun code => Trace M limits code s u) body) traceOld
  obtain ⟨old,new,l,r,agree⟩ := MomentumPrefix.first_batch M limits s t fit.gradientFits
    fit.computedFits fit.nextFits fit.inputFits stored ready gradients copyCast
  have candidateRun := (candidate_trace M limits t fit.gradientFits stored ready).1
  have lRun : run M (originalCode 0) s = some old := by simpa only [first_parts] using l.ran
  have rRun : run M candidateCode t = some new := by simpa only [candidate_parts] using r.ran
  have oldEq : old = u := Option.some.inj (lRun.symm.trans checked.ran)
  have newEq : new = candidateResult M t := Option.some.inj (rRun.symm.trans candidateRun.ran)
  refine ⟨u,checked,frameOld,?_,?_⟩
  · intro i later
    exact futureZero i (by have : 0 < i.val / 32768 := later; omega)
  · simpa only [oldEq, newEq, Fin.val_zero, Nat.zero_mul, Nat.zero_add] using agree

#axiomsClean first_group

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks
