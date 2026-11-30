import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MomentumBlocksBase

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open LaterMomentum (previous next computed input)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 17000000

theorem gradients_ne_computed (g : Fin 4) : ("input0" : RegionName) ≠ computed g := by fin_cases g <;> decide
theorem gradients_ne_next (g : Fin 4) : ("input0" : RegionName) ≠ next g := by fin_cases g <;> decide

def laterCodeAt (register : Nat → String) (g : Fin 4) (small fullWidth : Nat) : List ComputeStmt :=
  (LaterMomentum.accumulateSource small (register 0) g (previous g) (computed g)).surfaceBody ++
    ((OriginalEpilogueScatter.source fullWidth (register 1) g (previous g) (computed g) (next g)).surfaceBody ++
     (LaterMomentum.interpolateSource small (register 2) g (next g) (input g)).surfaceBody)

private def laterWritesAt (g : Fin 4) (small fullWidth : Nat) : List (RegionName × Nat) :=
  [(computed g,small),(next g,fullWidth),(input g,small)]

attribute [local irreducible] FirstMomentum.runCandidate SecondMomentum.runCandidate
  OriginalEpilogueScatter.execute LaterMomentum.accumulateRun LaterMomentum.interpolateRun in
private theorem later_group_at (M : Algebra Carrier) (limits : RegionName → Nat)
    (g : Fin 4) (register : Nat → String)
    (s t : State Carrier) (fit : Bounds limits g) (small fullWidth : Nat)
    (smallFit : small ≤ 32768) (fullFit : fullWidth ≤ 131072)
    (writeFits : ∀ i < small, g.val * 32768 + i < fullWidth)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (zeros : ∀ i : Fin fullWidth, g.val ≤ i.val / 32768 →
      (s.mem (previous g) i.val).read .bf16 = zeroWord M) :
    LaterGroupOutcome M limits g s t small fullWidth (laterCodeAt register g small fullWidth)
      (laterWritesAt g small fullWidth) := by
  unfold LaterGroupOutcome
  let firstName := register 0
  let scatterName := register 1
  let secondName := register 2
  let a := LaterMomentum.accumulateRun M small firstName g (previous g) (computed g) s
  let b := OriginalEpilogueScatter.execute M fullWidth scatterName g (previous g) (computed g) (next g) a.val
  let c := LaterMomentum.interpolateRun M small secondName g (next g) (input g) b.val
  let candidateFirst := FirstMomentum.runCandidate M fullWidth t
  have traceA : Trace M limits (LaterMomentum.accumulateSource small firstName g (previous g) (computed g)).surfaceBody s a.val :=
    ⟨a.property,LaterMomentum.accumulate_safe M small firstName g (previous g) (computed g) s limits
      fit.previousFits fit.gradientFits (smallFit.trans fit.computedFits)⟩
  have traceB : Trace M limits (OriginalEpilogueScatter.source fullWidth scatterName g
      (previous g) (computed g) (next g)).surfaceBody a.val b.val :=
    ⟨b.property,OriginalEpilogueScatter.safe M fullWidth scatterName g (previous g) (computed g) (next g) a.val
      limits fullFit fit.previousFits fit.computedFits (fullFit.trans fit.nextFits)⟩
  have traceC : Trace M limits (LaterMomentum.interpolateSource small secondName g (next g) (input g)).surfaceBody b.val c.val :=
    ⟨c.property,LaterMomentum.interpolate_safe M small secondName g (next g) (input g) b.val limits
      fit.nextFits fit.gradientFits (smallFit.trans fit.inputFits)⟩
  have frameA r i outside := LaterMomentum.accumulate_frame M small firstName g (previous g) (computed g) s r i outside
  have frameB r i outside := OriginalEpilogueScatter.frame M fullWidth scatterName g (previous g) (computed g) (next g) a.val r i outside
  have frameC r i outside := LaterMomentum.interpolate_frame M small secondName g (next g) (input g) b.val r i outside
  refine ⟨c.val,?_,?_,?_,?_⟩
  · exact traceA.concat (traceB.concat traceC)
  · intro region off outside
    exact (frameC region off (outside (input g,small) (by simp [laterWritesAt]))).trans
      ((frameB region off (outside (next g,fullWidth) (by simp [laterWritesAt]))).trans
        (frameA region off (outside (computed g,small) (by simp [laterWritesAt]))))
  · intro i later
    change (c.val.mem (next g) i.val).read .bf16 = zeroWord M
    rw [frameC _ _ (Or.inl (input_ne_next g).symm)]
    have write := OriginalEpilogueScatter.word_at M fullWidth scatterName g (previous g) (computed g) (next g) a.val
      i fullFit copyCast
    rw [write,if_neg (Ne.symm (Nat.ne_of_lt later)),Cell.read_same,
      frameA _ _ (Or.inl (previous_ne_computed g))]
    exact zeros i later.le
  · intro i inside
    let lane : Fin small := ⟨i,inside⟩
    have laneBound := inside.trans_le smallFit
    let flat : Fin fullWidth := ⟨g.val * 32768 + i,writeFits i inside⟩
    have equalGroup : flat.val / 32768 = g.val := by
      change (g.val * 32768 + i) / 32768 = g.val
      omega
    have equalLane : flat.val % 32768 = lane.val := by
      change (g.val * 32768 + i) % 32768 = i
      omega
    have chosen := LaterMomentum.accumulate_agrees M small fullWidth firstName g (previous g) (computed g) s t lane
      smallFit fullFit flat.isLt (gradients flat.val (flat.isLt.trans_le fullFit))
      (zeros flat (by rw [equalGroup]))
    have selected : (b.val.mem (next g) flat.val).read .bf16 =
        (candidateFirst.val.mem "candidate_vlerp" flat.val).read .bf16 := by
      rw [OriginalEpilogueScatter.word_at M fullWidth scatterName g (previous g) (computed g) (next g)
        a.val flat fullFit copyCast, equalGroup, if_pos rfl,equalLane,Cell.read_same]
      exact congrArg (Cell.read .bf16) chosen
    have kept : b.val.mem "input0" flat.val = candidateFirst.val.mem "input0" flat.val := by
      rw [frameB _ _ (Or.inl (gradients_ne_next g)),frameA _ _ (Or.inl (gradients_ne_computed g)),
        gradients flat.val (flat.isLt.trans_le fullFit),
        FirstMomentum.frameCandidate M fullWidth t "input0" flat.val (Or.inl (by decide))]
    exact LaterMomentum.interpolate_agrees M small fullWidth secondName g (next g) (input g) b.val candidateFirst.val
      lane smallFit fullFit flat.isLt kept selected

attribute [local irreducible] StageSources.originalStages in
private theorem later_body_exact (g : Fin 4) (nonzero : g.val ≠ 0) :
    laterCodeAt (LaterMomentum.stem g) g 32768 131072 = originalCode g := by
  unfold laterCodeAt originalCode
  exact congrArg₂ List.append (LaterMomentum.accumulate_exact g nonzero)
    (congrArg₂ List.append (LaterMomentum.scatter_exact g nonzero) (LaterMomentum.interpolate_exact g nonzero))

theorem later_group_with_code (M : Algebra Carrier) (limits : RegionName → Nat)
    (g : Fin 4) (register : Nat → String)
    (s t : State Carrier) (fit : Bounds limits g) (small fullWidth : Nat)
    (code : List ComputeStmt) (written : List (RegionName × Nat))
    (pinnedCode : laterCodeAt register g small fullWidth = code)
    (pinnedWrites : laterWritesAt g small fullWidth = written)
    (smallFit : small ≤ 32768) (fullFit : fullWidth ≤ 131072)
    (writeFits : ∀ i < small, g.val * 32768 + i < fullWidth)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (zeros : ∀ i : Fin fullWidth, g.val ≤ i.val / 32768 →
      (s.mem (previous g) i.val).read .bf16 = zeroWord M) :
    LaterGroupOutcome M limits g s t small fullWidth code written := by
  subst code
  subst written
  exact later_group_at M limits g register s t fit small fullWidth smallFit fullFit writeFits copyCast gradients zeros

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 12000 in
attribute [local irreducible] LaterGroupOutcome in
theorem later_group (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (nonzero : g.val ≠ 0) (s t : State Carrier) (fit : Bounds limits g)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (zeros : ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (previous g) i.val).read .bf16 = zeroWord M) :
    LaterGroupOutcome M limits g s t 32768 131072 (originalCode g) (originalWrites g) := by
  have group := g.isLt
  have writeFits (i : Nat) (inside : i < 32768) : g.val * 32768 + i < 131072 := by omega
  exact later_group_with_code M limits g (LaterMomentum.stem g) s t fit 32768 131072 (originalCode g) (originalWrites g)
    (later_body_exact g nonzero) rfl (Nat.le_refl _) (Nat.le_refl _) writeFits copyCast gradients zeros

#axiomsClean later_group_with_code
#axiomsClean later_group

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks
