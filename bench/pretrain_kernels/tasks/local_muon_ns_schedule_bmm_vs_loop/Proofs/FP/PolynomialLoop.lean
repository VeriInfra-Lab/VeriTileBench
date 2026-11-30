import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.PolynomialAgreement

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.PolynomialLoop

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open PolynomialAgreement (Agree)

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 18000000

def originalStep (g : Fin 4) (k : Fin 10) : List ComputeStmt :=
  let i := OriginalScheduleIteration.index g k
  StageSources.originalStages[i]! ++ StageSources.originalStages[i + 1]! ++
    StageSources.originalStages[i + 2]!

def candidateStep (k : Fin 10) : List ComputeStmt :=
  let i := CandidateScheduleIteration.index k
  StageSources.candidateStages[i]! ++ StageSources.candidateStages[i + 1]! ++
    StageSources.candidateStages[i + 2]!

def iterations : List (Fin 10) := [0,1,2,3,4,5,6,7,8,9]

def original (g : Fin 4) : List ComputeStmt :=
  iterations.flatMap (originalStep g)

def candidate : List ComputeStmt :=
  iterations.flatMap candidateStep

def originalWrites (g : Fin 4) : List (RegionName × Nat) :=
  iterations.flatMap (PolynomialAgreement.originalWrites g)

def candidateWrites : List (RegionName × Nat) :=
  iterations.flatMap PolynomialAgreement.candidateWrites

private theorem next_input (g : Fin 4) (k : Fin 9) (s t : State Carrier)
    (state : Agree 32768 g
      (OriginalScheduleIteration.updateOutput g k.castSucc)
      (CandidateScheduleIteration.updateOutput k.castSucc) s t) :
    Agree 32768 g (OriginalScheduleIteration.input g k.succ) (CandidateScheduleIteration.input k.succ) s t := by
  simpa only [OriginalScheduleIteration.input_next, CandidateScheduleIteration.input_next] using state

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages in
theorem agrees (rest : Algebra Carrier) (bounds : RegionName → Nat) (g : Fin 4)
    (oldFits : ∀ k, OriginalScheduleIteration.IterationBounds bounds g k)
    (newFits : ∀ k, CandidateScheduleIteration.IterationBounds bounds k)
    (s t : State Carrier)
    (same : Agree 32768 g (OriginalScheduleIteration.input g 0) (CandidateScheduleIteration.input 0) s t) :
    ∃ lastOld lastNew,
      Trace (OriginalGram.model rest) bounds (original g) s lastOld ∧
      Trace (OriginalGram.model rest) bounds candidate t lastNew ∧
      Agree 32768 g (OriginalScheduleIteration.updateOutput g 9) (CandidateScheduleIteration.updateOutput 9)
        lastOld lastNew ∧ Frames (originalWrites g) s lastOld ∧ Frames candidateWrites t lastNew := by
  obtain ⟨s0, t0, a0, b0, v0, x0, y0⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 0 (oldFits 0) (newFits 0) s t same
  obtain ⟨s1, t1, a1, b1, v1, x1, y1⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 1 (oldFits 1) (newFits 1) s0 t0 (next_input g 0 s0 t0 v0)
  obtain ⟨s2, t2, a2, b2, v2, x2, y2⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 2 (oldFits 2) (newFits 2) s1 t1 (next_input g 1 s1 t1 v1)
  obtain ⟨s3, t3, a3, b3, v3, x3, y3⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 3 (oldFits 3) (newFits 3) s2 t2 (next_input g 2 s2 t2 v2)
  obtain ⟨s4, t4, a4, b4, v4, x4, y4⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 4 (oldFits 4) (newFits 4) s3 t3 (next_input g 3 s3 t3 v3)
  obtain ⟨s5, t5, a5, b5, v5, x5, y5⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 5 (oldFits 5) (newFits 5) s4 t4 (next_input g 4 s4 t4 v4)
  obtain ⟨s6, t6, a6, b6, v6, x6, y6⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 6 (oldFits 6) (newFits 6) s5 t5 (next_input g 5 s5 t5 v5)
  obtain ⟨s7, t7, a7, b7, v7, x7, y7⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 7 (oldFits 7) (newFits 7) s6 t6 (next_input g 6 s6 t6 v6)
  obtain ⟨s8, t8, a8, b8, v8, x8, y8⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 8 (oldFits 8) (newFits 8) s7 t7 (next_input g 7 s7 t7 v7)
  obtain ⟨s9, t9, a9, b9, v9, x9, y9⟩ :=
    PolynomialAgreement.iteration_agrees rest bounds g 9 (oldFits 9) (newFits 9) s8 t8 (next_input g 8 s8 t8 v8)

  refine ⟨s9,t9,?_,?_,v9,?_,?_⟩
  · simpa only [original, iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil,originalStep,
        List.append_assoc] using a0.concat (a1.concat (a2.concat (a3.concat (a4.concat (a5.concat (a6.concat (a7.concat (a8.concat a9))))))))
  · simpa only [candidate, iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil,candidateStep,
        List.append_assoc] using b0.concat (b1.concat (b2.concat (b3.concat (b4.concat (b5.concat (b6.concat (b7.concat (b8.concat b9))))))))
  · simpa only [originalWrites,iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      x0.append (x1.append (x2.append (x3.append (x4.append (x5.append (x6.append (x7.append (x8.append x9))))))))
  · simpa only [candidateWrites,iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      y0.append (y1.append (y2.append (y3.append (y4.append (y5.append (y6.append (y7.append (y8.append y9))))))))

#axiomsClean agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.PolynomialLoop
