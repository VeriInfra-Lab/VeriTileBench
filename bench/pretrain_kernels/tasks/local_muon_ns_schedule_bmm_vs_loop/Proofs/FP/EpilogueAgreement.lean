import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalEpilogueArithmetic
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.EpilogueAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter (previous scaled mixed updated result)
open OriginalEpilogueArithmetic (polynomial)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 17500000

private def sourceTail (g : Fin 4) : List ComputeStmt :=
  let base := g.val * 40
  StageSources.originalStages[base + 36]! ++ (StageSources.originalStages[base + 37]! ++
    (StageSources.originalStages[base + 38]! ++ StageSources.originalStages[base + 39]!))

def candidateCode : List ComputeStmt :=
  StageSources.candidateStages[35]! ++ StageSources.candidateStages[36]!

abbrev originalWrites (g : Fin 4) : List (RegionName × Nat) :=
  [(scaled g,32768),(mixed g,131072),(updated g,32768),(result g,131072)]

structure Bounds (limits : RegionName → Nat) (g : Fin 4) : Prop where
  previousFits : 131072 ≤ limits (previous g)
  scaledFits : 32768 ≤ limits (scaled g)
  mixedFits : 131072 ≤ limits (mixed g)
  polynomialFits : 32768 ≤ limits (polynomial g)
  updatedFits : 32768 ≤ limits (updated g)
  resultFits : 131072 ≤ limits (result g)

def candidateResultAt (M : Algebra Carrier) (width : Nat) (s : State Carrier) : State Carrier :=
  let a := CandidateEpilogue.decayRun M width s
  (CandidateEpilogue.updateRun M width a.val).val

abbrev candidateResult (M : Algebra Carrier) := candidateResultAt M 131072

private def candidateBodyAt (width : Nat) : List ComputeStmt :=
  (CandidateEpilogue.decaySource width).surfaceBody ++ (CandidateEpilogue.updateSource width).surfaceBody

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.decayRunAt
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.updateRunAt in
private theorem candidate_trace_at (M : Algebra Carrier) (bounds : RegionName → Nat) (s : State Carrier)
    (width : Nat) (widthFits : width ≤ 131072)
    (input : 131072 ≤ bounds "parameter0") (temp : 131072 ≤ bounds "candidate_vmul")
    (poly : 131072 ≤ bounds "candidate_vbaddbmm_19") (output : width ≤ bounds "candidate_vadd") :
    Trace M bounds (candidateBodyAt width) s (candidateResultAt M width s) := by
  let a := CandidateEpilogue.decayRun M width s
  let b := CandidateEpilogue.updateRun M width a.val
  have first : Trace M bounds (CandidateEpilogue.decaySource width).surfaceBody s a.val :=
    ⟨a.property,CandidateEpilogue.decay_safe M width s bounds widthFits input (widthFits.trans temp)⟩
  have second : Trace M bounds (CandidateEpilogue.updateSource width).surfaceBody a.val b.val :=
    ⟨b.property,CandidateEpilogue.update_safe M width a.val bounds widthFits temp poly output⟩
  exact first.concat second

attribute [local irreducible] StageSources.candidateStages candidateResultAt in
theorem candidate_trace (M : Algebra Carrier) (bounds : RegionName → Nat) (s : State Carrier)
    (input : 131072 ≤ bounds "parameter0") (temp : 131072 ≤ bounds "candidate_vmul")
    (poly : 131072 ≤ bounds "candidate_vbaddbmm_19") (output : 131072 ≤ bounds "candidate_vadd") :
    Trace M bounds candidateCode s (candidateResult M s) := by
  have code : candidateBodyAt 131072 = candidateCode :=
    congrArg₂ List.append CandidateEpilogue.decay_exact CandidateEpilogue.update_exact
  exact Eq.mp (congrArg (fun c => Trace M bounds c s (candidateResult M s)) code)
    (candidate_trace_at M bounds s 131072 (Nat.le_refl _) input temp poly output)

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.decayRunAt
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.updateRunAt in
private theorem candidate_frame_at (M : Algebra Carrier) (width : Nat) (s : State Carrier) :
    Frames [("candidate_vmul",width),("candidate_vadd",width)] s (candidateResultAt M width s) := by
  intro r i outside
  exact (CandidateEpilogue.update_frame M width (CandidateEpilogue.decayRun M width s).val r i
    (outside ("candidate_vadd",width) (by simp))).trans
    (CandidateEpilogue.decay_frame M width s r i (outside ("candidate_vmul",width) (by simp)))

theorem candidate_frame (M : Algebra Carrier) (s : State Carrier) :
    Frames [("candidate_vmul",131072),("candidate_vadd",131072)] s (candidateResult M s) :=
  candidate_frame_at M 131072 s

theorem localIndex (g : Fin 4) (i : Fin 32768) :
    (g.val * 32768 + i.val) / 32768 = g.val ∧
    (g.val * 32768 + i.val) % 32768 = i.val := by
  have inside := i.isLt
  omega

theorem poly_ne_scaled (g : Fin 4) : polynomial g ≠ scaled g := by fin_cases g <;> decide
theorem poly_ne_mixed (g : Fin 4) : polynomial g ≠ mixed g := by fin_cases g <;> decide
theorem previous_ne_scaled (g : Fin 4) : previous g ≠ scaled g := by fin_cases g <;> decide
theorem mixed_ne_updated (g : Fin 4) : mixed g ≠ updated g := by fin_cases g <;> decide

private def originalBodyAt (g : Fin 4) (small fullWidth : Nat) : List ComputeStmt :=
  let stem offset := "r" ++ toString (g.val * 40 + offset)
  (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decaySource small (stem 36) g (previous g) (scaled g)).surfaceBody ++
    ((VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.source fullWidth (stem 37) g (previous g) (scaled g) (mixed g)).surfaceBody ++
      ((VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.updateSource small (stem 38) g (mixed g) (polynomial g) (updated g)).surfaceBody ++
        (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.source fullWidth (stem 39) g (mixed g) (updated g) (result g)).surfaceBody))

abbrev originalCode (g : Fin 4) : List ComputeStmt := originalBodyAt g 32768 131072

private abbrev originalWritesAt (g : Fin 4) (small fullWidth : Nat) : List (RegionName × Nat) :=
  [(scaled g,small),(mixed g,fullWidth),(updated g,small),(result g,fullWidth)]

def OriginalGroupOutcome (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (s t : State Carrier) (small fullWidth : Nat) : Prop :=
    ∃ final,
      Trace M limits (originalBodyAt g small fullWidth) s final ∧
      Frames (originalWritesAt g small fullWidth) s final ∧
      (∀ i : Fin small,
       final.mem (result g) (g.val * 32768 + i.val) =
         (candidateResultAt M fullWidth t).mem "candidate_vadd" (g.val * 32768 + i.val)) ∧
      (∀ i : Fin fullWidth, i.val / 32768 ≠ g.val →
       final.mem (result g) i.val = Cell.mk .bf16 ((s.mem (previous g) i.val).read .bf16))

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.decayRunAt
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.CandidateEpilogue.updateRunAt
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decayRun VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.updateRun
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.execute in
private theorem original_group_at (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fit : Bounds limits g) (s t : State Carrier)
    (small fullWidth : Nat) (smallFits : small ≤ 32768) (largeFits : fullWidth ≤ 131072)
    (writeFits : ∀ i < small, g.val * 32768 + i < fullWidth)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (parameters : ∀ i : Fin small,
      (s.mem (previous g) (g.val * 32768 + i.val)).read .bf16 =
        (t.mem "parameter0" (g.val * 32768 + i.val)).read .bf16)
    (polynomials : ∀ i < 32768,
      s.mem (polynomial g) i = t.mem "candidate_vbaddbmm_19" (g.val * 32768 + i)) :
    OriginalGroupOutcome M limits g s t small fullWidth := by
  unfold OriginalGroupOutcome
  let decayName := "r" ++ toString (g.val * 40 + 36)
  let scatterName := "r" ++ toString (g.val * 40 + 37)
  let updateName := "r" ++ toString (g.val * 40 + 38)
  let finishName := "r" ++ toString (g.val * 40 + 39)
  let a := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decayRun M small decayName g (previous g) (scaled g) s
  let b := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.execute M fullWidth scatterName g (previous g) (scaled g) (mixed g) a.val
  let c := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.updateRun M small updateName g (mixed g) (polynomial g) (updated g) b.val
  let d := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.execute M fullWidth finishName g (mixed g) (updated g) (result g) c.val
  let newDecay := CandidateEpilogue.decayRun M fullWidth t
  have ranA : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decaySource small decayName g
      (previous g) (scaled g)).surfaceBody s a.val :=
    ⟨a.property,VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decay_safe M small decayName g (previous g) (scaled g) s limits
      smallFits fit.previousFits (smallFits.trans fit.scaledFits)⟩
  have ranB : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.source fullWidth scatterName g
      (previous g) (scaled g) (mixed g)).surfaceBody a.val b.val :=
    ⟨b.property,VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.safe M fullWidth scatterName g (previous g) (scaled g) (mixed g) a.val limits
      largeFits fit.previousFits fit.scaledFits (largeFits.trans fit.mixedFits)⟩
  have ranC : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.updateSource small updateName g
      (mixed g) (polynomial g) (updated g)).surfaceBody b.val c.val :=
    ⟨c.property,VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.update_safe M small updateName g
      (mixed g) (polynomial g) (updated g) b.val limits smallFits fit.mixedFits fit.polynomialFits (smallFits.trans fit.updatedFits)⟩
  have ranD : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.source fullWidth finishName g
      (mixed g) (updated g) (result g)).surfaceBody c.val d.val :=
    ⟨d.property,VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.safe M fullWidth finishName g (mixed g) (updated g) (result g) c.val limits
      largeFits fit.mixedFits fit.updatedFits (largeFits.trans fit.resultFits)⟩
  have frameA r i outside := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decay_frame M small decayName g (previous g) (scaled g) s r i outside
  have frameB r i outside := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.frame M fullWidth scatterName g (previous g) (scaled g) (mixed g) a.val r i outside
  have frameC r i outside := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.update_frame M small updateName g (mixed g) (polynomial g) (updated g) b.val r i outside
  have frameD r i outside := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.frame M fullWidth finishName g (mixed g) (updated g) (result g) c.val r i outside
  refine ⟨d.val,?_,?_,?_,?_⟩
  · exact ranA.concat (ranB.concat (ranC.concat ranD))
  · intro r i outside
    exact (frameD r i (outside (result g,fullWidth) (by simp [originalWritesAt]))).trans
      ((frameC r i (outside (updated g,small) (by simp [originalWritesAt]))).trans
        ((frameB r i (outside (mixed g,fullWidth) (by simp [originalWritesAt]))).trans
          (frameA r i (outside (scaled g,small) (by simp [originalWritesAt])))))
  · intro i
    let flat : Fin fullWidth := ⟨g.val * 32768 + i.val, writeFits i.val i.isLt⟩
    obtain ⟨sameGroup,sameLane⟩ := localIndex g ⟨i.val,i.isLt.trans_le smallFits⟩
    have decayed := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decay_agrees_at M small fullWidth decayName "r35" g
      (previous g) (scaled g) s t i smallFits largeFits flat.isLt (parameters i)
    have mixedWord := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.word_at M fullWidth scatterName g (previous g) (scaled g) (mixed g)
      a.val flat largeFits copyCast
    have mixedValue : b.val.mem (mixed g) flat.val = newDecay.val.mem "candidate_vmul" flat.val := by
      have typed := CandidateEpilogue.decay_typed M fullWidth t flat.val flat.isLt
      rw [mixedWord,show flat.val / 32768 = g.val from sameGroup,
        if_pos rfl,show flat.val % 32768 = i.val from sameLane]
      change Cell.mk .bf16 (((VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.decayRun M small decayName g
        (previous g) (scaled g) s).val.mem (scaled g) i.val).read .bf16) =
          newDecay.val.mem "candidate_vmul" flat.val
      rw [decayed]
      exact typed
    have p (j : Nat) (inside : j < 32768) :
        b.val.mem (polynomial g) j = newDecay.val.mem "candidate_vbaddbmm_19" (g.val * 32768 + j) := by
      rw [frameB _ _ (Or.inl (poly_ne_mixed g)), frameA _ _ (Or.inl (poly_ne_scaled g)),
        polynomials j inside,CandidateEpilogue.decay_frame _ _ _ _ _
          (Or.inl (by decide : ("candidate_vbaddbmm_19" : RegionName) ≠ "candidate_vmul"))]
    have updatedWord := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.update_agrees_at M small fullWidth updateName "r36" g
      (mixed g) (polynomial g) (updated g) "candidate_vbaddbmm_19" b.val newDecay.val i smallFits largeFits
      flat.isLt mixedValue p
    have out := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.word_at M fullWidth finishName g (mixed g) (updated g) (result g)
      c.val flat largeFits copyCast
    rw [show g.val * 32768 + i.val = flat.val from rfl, out,
      show flat.val / 32768 = g.val from sameGroup, if_pos rfl,
      show flat.val % 32768 = i.val from sameLane]
    change Cell.mk .bf16 (((VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic.updateRun M small updateName g
      (mixed g) (polynomial g) (updated g) b.val).val.mem (updated g) i.val).read .bf16) =
      (candidateResultAt M fullWidth t).mem "candidate_vadd" flat.val
    rw [updatedWord]
    exact CandidateEpilogue.update_typed M fullWidth newDecay.val flat.val flat.isLt
  · intro i other
    have out := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.word_at M fullWidth finishName g (mixed g) (updated g) (result g)
      c.val i largeFits copyCast
    have keep := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.word_at M fullWidth scatterName g (previous g) (scaled g) (mixed g)
      a.val i largeFits copyCast
    rw [out,if_neg other,frameC _ _ (Or.inl (mixed_ne_updated g)),keep,if_neg other,
      frameA _ _ (Or.inl (previous_ne_scaled g))]
    rfl

attribute [local irreducible] StageSources.originalStages in
theorem original_code_exact (g : Fin 4) : originalCode g = sourceTail g := by
  unfold originalCode originalBodyAt sourceTail
  exact congrArg₂ List.append (OriginalEpilogueArithmetic.decay_exact g)
    (congrArg₂ List.append (OriginalEpilogueScatter.scaled_exact g)
      (congrArg₂ List.append (OriginalEpilogueArithmetic.update_exact g) (OriginalEpilogueScatter.updated_exact g)))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 12000 in
attribute [local irreducible] OriginalGroupOutcome in
theorem original_group (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fit : Bounds limits g) (s t : State Carrier)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (parameters : ∀ i : Fin 32768,
      (s.mem (previous g) (g.val * 32768 + i.val)).read .bf16 =
        (t.mem "parameter0" (g.val * 32768 + i.val)).read .bf16)
    (polynomials : ∀ i < 32768,
      s.mem (polynomial g) i = t.mem "candidate_vbaddbmm_19" (g.val * 32768 + i)) :
    OriginalGroupOutcome M limits g s t 32768 131072 := by
  have group := g.isLt
  have writeFits (i : Nat) (inside : i < 32768) : g.val * 32768 + i < 131072 := by omega
  exact original_group_at M limits g fit s t 32768 131072
    (Nat.le_refl _) (Nat.le_refl _) writeFits copyCast parameters polynomials

#axiomsClean candidate_trace
#axiomsClean candidate_frame
#axiomsClean original_group

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.EpilogueAgreement
