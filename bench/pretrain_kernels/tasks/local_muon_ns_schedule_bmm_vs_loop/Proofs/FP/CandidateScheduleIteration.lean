import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.CandidateScheduleSquare
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.CandidateScheduleUpdate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidateGram
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleIteration

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17500000

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open PolynomialStageSources (coefficients)


abbrev index := GramStages.candidateIndex
abbrev input := GramStages.candidateInput
abbrev gramOutput := GramStages.candidateOutput
abbrev squareOutput := PolynomialStageSources.candidateSquareOutput
abbrev updateOutput := PolynomialStageSources.candidateUpdateOutput
abbrev gram := GramStages.candidate

def square (k : Fin 10) : ComputeKernel :=
  PolynomialStageSources.candidateSquare (coefficients k) ("r" ++ toString (index k + 1))
    (gramOutput k) (squareOutput k)

def update (k : Fin 10) : ComputeKernel :=
  PolynomialStageSources.candidateUpdate (coefficients k) ("r" ++ toString (index k + 2))
    (squareOutput k) (input k) (updateOutput k)

theorem input_next (k : Fin 9) : input k.succ = updateOutput k.castSucc := by
  fin_cases k <;> decide

theorem input_ne_gram (k : Fin 10) : input k ≠ gramOutput k := by
  fin_cases k <;> decide

theorem input_ne_square (k : Fin 10) : input k ≠ squareOutput k := by
  fin_cases k <;> decide

theorem input_ne_update (k : Fin 10) : input k ≠ updateOutput k := by
  fin_cases k <;> decide

theorem gram_ne_square (k : Fin 10) : gramOutput k ≠ squareOutput k := by
  fin_cases k <;> decide

theorem square_ne_update (k : Fin 10) : squareOutput k ≠ updateOutput k := by
  fin_cases k <;> decide

abbrev gram_exact := GramStages.candidate_source
abbrev square_exact := PolynomialStageSources.candidate_square_source
abbrev update_exact := PolynomialStageSources.candidate_update_source

structure IterationBounds (bounds : RegionName → Nat) (k : Fin 10) : Prop where
  inputFits : 131072 ≤ bounds (input k)
  gramFits : 65536 ≤ bounds (gramOutput k)
  squareFits : 65536 ≤ bounds (squareOutput k)
  updateFits : 131072 ≤ bounds (updateOutput k)

attribute [local irreducible] StageSources.candidateStages in
private theorem assemble_trace (rest : Algebra Carrier) (bounds : RegionName → Nat) (k : Fin 10)
    (s a b t : State Carrier)
    (first : Trace (OriginalGram.model rest) bounds (gram k).surfaceBody s a)
    (second : Trace (OriginalGram.model rest) bounds (square k).surfaceBody a b)
    (third : Trace (OriginalGram.model rest) bounds (update k).surfaceBody b t) :
    Trace (OriginalGram.model rest) bounds
      (StageSources.candidateStages[index k]! ++ StageSources.candidateStages[index k + 1]! ++
        StageSources.candidateStages[index k + 2]!) s t := by
  have firstBody : (gram k).surfaceBody = StageSources.candidateStages[index k]! := gram_exact k
  have secondBody : (square k).surfaceBody = StageSources.candidateStages[index k + 1]! := square_exact k
  have thirdBody : (update k).surfaceBody = StageSources.candidateStages[index k + 2]! := update_exact k
  rw [← firstBody, ← secondBody, ← thirdBody]
  exact first.concat (second.concat third)

attribute [local irreducible] StageSources.candidateStages in
theorem iteration_trace (rest : Algebra Carrier) (bounds : RegionName → Nat) (k : Fin 10)
    (fit : IterationBounds bounds k) (s : State Carrier) :
    ∃ a b t,
      Trace (OriginalGram.model rest) bounds
        (StageSources.candidateStages[index k]! ++ StageSources.candidateStages[index k + 1]! ++
          StageSources.candidateStages[index k + 2]!) s t ∧
      (∀ (g : Fin 4) (i j : Fin 128),
        a.mem (gramOutput k) (g.val * 16384 + (i.val * 128 + j.val)) =
          CandidateGram.Parameterized.gramBlock rest (input k) s g (i,j,PUnit.unit)) ∧
      (∀ (g : Fin 4) (i j : Fin 128),
        b.mem (squareOutput k) (g.val * 16384 + (i.val * 128 + j.val)) =
          CandidateScheduleSquare.resultCell (coefficients k) rest (gramOutput k) a g (i,j,PUnit.unit)) ∧
      (∀ (g : Fin 4) (i : Fin 32768),
        t.mem (updateOutput k) (g.val * 32768 + i.val) =
          CandidateScheduleUpdate.resultCell (coefficients k) rest (squareOutput k) (input k) b g
            (FP.DenseTile.matrixIndex 128 256 i.val i.isLt)) ∧
      (∀ (r : RegionName) i, r ≠ gramOutput k ∨ 65536 ≤ i → a.mem r i = s.mem r i) ∧
      (∀ (r : RegionName) i, r ≠ squareOutput k ∨ 65536 ≤ i → b.mem r i = a.mem r i) ∧
      (∀ (r : RegionName) i, r ≠ updateOutput k ∨ 131072 ≤ i → t.mem r i = b.mem r i) := by
  obtain ⟨a,gramTrace,gramRead,gramFrame⟩ :=
    CandidateGram.Parameterized.run_all rest ("r" ++ toString (index k))
      (input k) (gramOutput k) bounds fit.inputFits fit.gramFits (input_ne_gram k) s
  obtain ⟨b,squareTrace,squareRead,squareFrame⟩ :=
    CandidateScheduleSquare.run_all (coefficients k) rest ("r" ++ toString (index k + 1))
      (gramOutput k) (squareOutput k) bounds fit.gramFits fit.squareFits (gram_ne_square k) a
  obtain ⟨t,updateTrace,updateRead,updateFrame⟩ :=
    CandidateScheduleUpdate.run_all (coefficients k) rest ("r" ++ toString (index k + 2))
      (squareOutput k) (input k) (updateOutput k) bounds fit.squareFits fit.inputFits fit.updateFits
      (square_ne_update k) (input_ne_update k) b
  refine ⟨a,b,t,?_,?_,?_,?_,?_,?_,?_⟩
  · exact assemble_trace rest bounds k s a b t gramTrace squareTrace updateTrace
  · exact gramRead
  · exact squareRead
  · exact updateRead
  · exact gramFrame
  · exact squareFrame
  · exact updateFrame

#axiomsClean iteration_trace


end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.CandidateScheduleIteration
