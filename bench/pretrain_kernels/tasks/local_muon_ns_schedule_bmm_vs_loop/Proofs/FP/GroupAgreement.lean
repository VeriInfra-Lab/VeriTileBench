import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.MomentumBlocks
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.GroupMatrix
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.EpiloguePair

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18500000

def originalTail (g : Fin 4) : List ComputeStmt :=
  NormalizeBlocks.code g ++ (PolynomialLoop.original g ++ EpilogueAgreement.originalCode g)

def candidateTail : List ComputeStmt :=
  NormalizeBlocks.candidateCode ++ (PolynomialLoop.candidate ++ EpilogueAgreement.candidateCode)

def originalTailWrites (g : Fin 4) : List (RegionName × Nat) :=
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.originalWindows g ++ (PolynomialLoop.originalWrites g ++ EpilogueAgreement.originalWrites g)

def candidateTailWrites : List (RegionName × Nat) :=
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.candidateWindows ++ (PolynomialLoop.candidateWrites ++
    candidateEpilogueWrites)

def originalCode (g : Fin 4) : List ComputeStmt := MomentumBlocks.originalCode g ++ originalTail g

def candidateCode : List ComputeStmt := MomentumBlocks.candidateCode ++ candidateTail

def originalWrites (g : Fin 4) : List (RegionName × Nat) :=
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g ++ originalTailWrites g

def candidateWrites : List (RegionName × Nat) := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateWrites ++ candidateTailWrites

structure Bounds (limits : RegionName → Nat) : Prop where
  momentum : ∀ g, VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.Bounds limits g
  originalNorm : ∀ g, VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.OriginalBounds limits g
  candidateNorm : VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.CandidateBounds limits
  originalPolynomial : ∀ g k, OriginalScheduleIteration.IterationBounds limits g k
  candidatePolynomial : ∀ k, CandidateScheduleIteration.IterationBounds limits k
  epilogue : ∀ g, EpilogueAgreement.Bounds limits g
  candidateMomentum : 131072 ≤ limits "candidate_vlerp"
  parameter : 131072 ≤ limits "parameter0"
  candidateDecay : 131072 ≤ limits "candidate_vmul"
  candidatePolynomialResult : 131072 ≤ limits "candidate_vbaddbmm_19"
  candidateResult : 131072 ≤ limits "candidate_vadd"

def LiveParameters (g : Fin 4) (s t : State Carrier) : Prop :=
  ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
    (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16 = (t.mem "parameter0" i.val).read .bf16

theorem name_outside {writes : List (RegionName × Nat)} {r : RegionName} (i : Nat)
    (distinct : r ∉ writes.map Prod.fst) : Outside writes r i := by
  intro w present
  left
  intro eq
  apply distinct
  rw [eq]
  exact List.mem_map.mpr ⟨w,present,rfl⟩

private theorem original_parameter_kept (g : Fin 4) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g ∉
      (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.originalWindows g ++ PolynomialLoop.originalWrites g).map Prod.fst := by
  fin_cases g <;> decide

private theorem candidate_parameter_kept :
    ("parameter0" : RegionName) ∉
      (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.candidateWindows ++ PolynomialLoop.candidateWrites).map Prod.fst := by decide

theorem momentum_parameter_kept (g : Fin 4) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g ∉ (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g).map Prod.fst := by
  fin_cases g <;> decide

theorem candidate_momentum_parameter_kept :
    ("parameter0" : RegionName) ∉ VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateWrites.map Prod.fst := by decide

theorem momentum_zero_kept (g : Fin 4) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.next g ∉ (originalTailWrites g).map Prod.fst := by
  fin_cases g <;> decide

theorem gradients_kept (g : Fin 4) :
    ("input0" : RegionName) ∉ (originalWrites g).map Prod.fst := by
  fin_cases g <;> decide

theorem parameter_next (g : Fin 3) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g.succ = VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g.castSucc := by
  fin_cases g <;> decide

theorem normalized_input (g : Fin 4) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.input g = VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.input g := rfl

theorem original_poly_input (g : Fin 4) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.output g = OriginalScheduleIteration.input g 0 := rfl

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages
  EpilogueAgreement.candidateResultAt in
theorem group_tail (rest : Algebra Carrier) (limits : RegionName → Nat)
    (g : Fin 4) (fits : Bounds limits) (s t : State Carrier)
    (parameters : LiveParameters g s t)
    (gradient : ∀ i < 32768, s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.NormalizeBlocks.input g) i =
      t.mem "candidate_vlerp_1" (g.val * 32768 + i)) :
    ∃ left right,
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits (originalTail g) s left ∧
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits candidateTail t right ∧
      Frames (originalTailWrites g) s left ∧ Frames candidateTailWrites t right ∧
      (∀ i : Fin 32768,
        left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) (g.val * 32768 + i.val) =
          right.mem "candidate_vadd" (g.val * 32768 + i.val)) ∧
      (∀ i : Fin 131072, i.val / 32768 ≠ g.val →
        left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val =
          Cell.mk .bf16 ((s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16)) := by
  let M := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest
  have identity (p : Option ComputeDType) (x : Carrier) : M.cast p .bf16 .bf16 x = x :=
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same rest p .bf16 x
  obtain ⟨lp,rp,leftTrace,rightTrace,leftFrames,rightFrames,poly⟩ :=
    group_matrix_prefix rest limits g (fits.originalNorm g) fits.candidateNorm
      (fits.originalPolynomial g) fits.candidatePolynomial s t gradient
  have coefficient (i : Fin 32768) :
      (lp.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) (g.val * 32768 + i.val)).read .bf16 =
        (rp.mem "parameter0" (g.val * 32768 + i.val)).read .bf16 := by
    let flat : Fin 131072 := ⟨g.val * 32768 + i.val, by have := i.isLt; have := g.isLt; omega⟩
    have group := (EpilogueAgreement.localIndex g i).1
    rw [leftFrames _ _ (name_outside _ (original_parameter_kept g)),
      rightFrames _ _ (name_outside _ candidate_parameter_kept)]
    exact parameters flat (by simpa only [flat,group] using (Nat.le_refl g.val))
  obtain ⟨left,right,epilogue⟩ := paired_epilogue M limits g lp rp (fits.epilogue g)
    fits.parameter fits.candidateDecay fits.candidatePolynomialResult fits.candidateResult
    identity coefficient poly
  refine ⟨left,right,?_,?_,?_,?_,?_,?_⟩
  · unfold originalTail
    rw [← List.append_assoc]
    exact leftTrace.concat epilogue.originalTrace
  · unfold candidateTail
    rw [← List.append_assoc]
    exact rightTrace.concat epilogue.candidateTrace
  · unfold originalTailWrites
    rw [← List.append_assoc]
    exact leftFrames.append epilogue.originalFrame
  · unfold candidateTailWrites
    rw [← List.append_assoc]
    exact rightFrames.append epilogue.candidateFrame
  · exact epilogue.output
  · intro i offGroup
    have before : lp.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val =
        s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val :=
      leftFrames (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val
        (name_outside i.val (original_parameter_kept g))
    have copied : left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val =
        Cell.mk .bf16 ((lp.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16) :=
      epilogue.offGroup i offGroup
    exact copied.trans (congrArg (fun c : Cell Carrier => Cell.mk .bf16 (c.read .bf16)) before)

#axiomsClean group_tail

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement
