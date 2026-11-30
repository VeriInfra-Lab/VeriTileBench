import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.PolynomialAgreement

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.PolynomialLoop

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open PolynomialAgreement (Agree)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 18000000

def originalStep (g : Fin 4) (k : Fin 5) : List ComputeStmt :=
  let i := OriginalPolynomialStages.index g k
  StageSources.originalStages[i]! ++ StageSources.originalStages[i + 1]! ++
    StageSources.originalStages[i + 2]!

def candidateStep (k : Fin 5) : List ComputeStmt :=
  let i := CandidatePolynomialStages.index k
  StageSources.candidateStages[i]! ++ StageSources.candidateStages[i + 1]! ++
    StageSources.candidateStages[i + 2]!

def iterations : List (Fin 5) := [0,1,2,3,4]

def original (g : Fin 4) : List ComputeStmt :=
  iterations.flatMap (originalStep g)

def candidate : List ComputeStmt :=
  iterations.flatMap candidateStep

def originalWrites (g : Fin 4) : List (RegionName × Nat) :=
  iterations.flatMap (PolynomialAgreement.originalWrites g)

def candidateWrites : List (RegionName × Nat) :=
  iterations.flatMap PolynomialAgreement.candidateWrites

private theorem next_input (g : Fin 4) (k : Fin 4) (s t : State Carrier)
    (state : Agree 32768 g
      (OriginalPolynomialStages.updateOutput g k.castSucc)
      (CandidatePolynomialStages.updateOutput k.castSucc) s t) :
    Agree 32768 g (OriginalPolynomialStages.input g k.succ) (CandidatePolynomialStages.input k.succ) s t := by
  simpa only [OriginalPolynomialStages.input_next, CandidatePolynomialStages.input_next] using state

attribute [local irreducible] StageSources.originalStages StageSources.candidateStages in
theorem agrees (rest : Algebra Carrier) (bounds : RegionName → Nat) (g : Fin 4)
    (oldFits : ∀ k, OriginalPolynomialStages.IterationBounds bounds g k)
    (newFits : ∀ k, CandidatePolynomialStages.IterationBounds bounds k)
    (s t : State Carrier)
    (same : Agree 32768 g (OriginalPolynomialStages.input g 0) (CandidatePolynomialStages.input 0) s t) :
    ∃ lastOld lastNew,
      Trace (OriginalGram.model rest) bounds (original g) s lastOld ∧
      Trace (OriginalGram.model rest) bounds candidate t lastNew ∧
      Agree 32768 g (OriginalPolynomialStages.updateOutput g 4) (CandidatePolynomialStages.updateOutput 4)
        lastOld lastNew ∧ Frames (originalWrites g) s lastOld ∧ Frames candidateWrites t lastNew := by
  obtain ⟨s0,t0,a0,b0,v0,x0,y0⟩ := PolynomialAgreement.iteration_agrees rest bounds g 0
    (oldFits 0) (newFits 0) s t same
  obtain ⟨s1,t1,a1,b1,v1,x1,y1⟩ := PolynomialAgreement.iteration_agrees rest bounds g 1
    (oldFits 1) (newFits 1) s0 t0 (next_input g 0 s0 t0 v0)
  obtain ⟨s2,t2,a2,b2,v2,x2,y2⟩ := PolynomialAgreement.iteration_agrees rest bounds g 2
    (oldFits 2) (newFits 2) s1 t1 (next_input g 1 s1 t1 v1)
  obtain ⟨s3,t3,a3,b3,v3,x3,y3⟩ := PolynomialAgreement.iteration_agrees rest bounds g 3
    (oldFits 3) (newFits 3) s2 t2 (next_input g 2 s2 t2 v2)
  obtain ⟨s4,t4,a4,b4,v4,x4,y4⟩ := PolynomialAgreement.iteration_agrees rest bounds g 4
    (oldFits 4) (newFits 4) s3 t3 (next_input g 3 s3 t3 v3)
  refine ⟨s4,t4,?_,?_,v4,?_,?_⟩
  · simpa only [original, iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil,originalStep,
        List.append_assoc] using a0.concat (a1.concat (a2.concat (a3.concat a4)))
  · simpa only [candidate, iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil,candidateStep,
        List.append_assoc] using b0.concat (b1.concat (b2.concat (b3.concat b4)))
  · simpa only [originalWrites,iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      x0.append (x1.append (x2.append (x3.append x4)))
  · simpa only [candidateWrites,iterations,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      y0.append (y1.append (y2.append (y3.append y4)))

#axiomsClean agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.PolynomialLoop
