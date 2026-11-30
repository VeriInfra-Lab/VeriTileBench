import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalScheduleSquare
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalScheduleUpdate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalGram
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalScheduleIteration

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open PolynomialStageSources (coefficients)


abbrev index := GramStages.originalIndex
abbrev input := GramStages.originalInput
abbrev gramOutput := GramStages.originalOutput
abbrev squareOutput := PolynomialStageSources.originalSquareOutput
abbrev updateOutput := PolynomialStageSources.originalUpdateOutput
abbrev gram := GramStages.original

def square (g : Fin 4) (k : Fin 10) : ComputeKernel :=
  PolynomialStageSources.originalSquare (coefficients k) ("r" ++ toString (index g k + 1))
    (gramOutput g k) (squareOutput g k)

def update (g : Fin 4) (k : Fin 10) : ComputeKernel :=
  PolynomialStageSources.originalUpdate (coefficients k) ("r" ++ toString (index g k + 2))
    (squareOutput g k) (input g k) (updateOutput g k)

theorem input_next (g : Fin 4) (k : Fin 9) : input g k.succ = updateOutput g k.castSucc := by
  fin_cases g <;> fin_cases k <;> decide

theorem gram_preserves_input (g : Fin 4) (k : Fin 10) : input g k ≠ gramOutput g k := by
  fin_cases g <;> fin_cases k <;> decide

theorem square_preserves_input (g : Fin 4) (k : Fin 10) : input g k ≠ squareOutput g k := by
  fin_cases g <;> fin_cases k <;> decide

abbrev gram_exact := GramStages.original_source
abbrev square_exact := PolynomialStageSources.original_square_source
abbrev update_exact := PolynomialStageSources.original_update_source

structure IterationBounds (bounds : RegionName → Nat) (g : Fin 4) (k : Fin 10) : Prop where
  inputFits : 32768 ≤ bounds (input g k)
  gramFits : 16384 ≤ bounds (gramOutput g k)
  squareFits : 16384 ≤ bounds (squareOutput g k)
  updateFits : 32768 ≤ bounds (updateOutput g k)

attribute [local irreducible] OriginalGram.Parameterized.execute OriginalScheduleSquare.execute
  OriginalScheduleUpdate.execute

theorem iteration_trace (rest : Algebra Carrier) (bounds : RegionName → Nat) (g : Fin 4) (k : Fin 10)
    (fit : IterationBounds bounds g k) (s : State Carrier) :
    ∃ a b t,
      Trace (OriginalGram.model rest) bounds
        (StageSources.originalStages[index g k]! ++ StageSources.originalStages[index g k + 1]! ++
          StageSources.originalStages[index g k + 2]!) s t ∧
      (∀ i j : Fin 128, a.mem (gramOutput g k) (i.val * 128 + j.val) =
        OriginalGram.Parameterized.gram rest (input g k) s (i,j,PUnit.unit)) ∧
      (∀ i j : Fin 128, b.mem (squareOutput g k) (i.val * 128 + j.val) =
        OriginalScheduleSquare.resultCell (coefficients k) rest (gramOutput g k) a (i,j,PUnit.unit)) ∧
      (∀ (i : Fin 128) (j : Fin 256), t.mem (updateOutput g k) (i.val * 256 + j.val) =
        OriginalScheduleUpdate.resultCell (coefficients k) rest (squareOutput g k) (input g k) b (i,j,PUnit.unit)) ∧
      Frames [(gramOutput g k,16384)] s a ∧
      Frames [(squareOutput g k,16384)] a b ∧
      Frames [(updateOutput g k,32768)] b t := by
  let old := OriginalGram.Parameterized.execute rest ("r" ++ toString (index g k))
    (input g k) (gramOutput g k) s
  let sq := OriginalScheduleSquare.execute (coefficients k) rest ("r" ++ toString (index g k + 1))
    (gramOutput g k) (squareOutput g k) old.val
  let updated := OriginalScheduleUpdate.execute (coefficients k) rest ("r" ++ toString (index g k + 2))
    (squareOutput g k) (input g k) (updateOutput g k) sq.val
  have gramTrace : Trace (OriginalGram.model rest) bounds (gram g k).surfaceBody s old.val :=
    ⟨old.property, OriginalGram.Parameterized.safe rest ("r" ++ toString (index g k))
      (input g k) (gramOutput g k) s bounds fit.inputFits fit.gramFits⟩
  have squareTrace : Trace (OriginalGram.model rest) bounds (square g k).surfaceBody old.val sq.val :=
    ⟨sq.property, OriginalScheduleSquare.safe (coefficients k) rest ("r" ++ toString (index g k + 1))
      (gramOutput g k) (squareOutput g k) old.val bounds fit.gramFits fit.squareFits⟩
  have updateTrace : Trace (OriginalGram.model rest) bounds (update g k).surfaceBody sq.val updated.val :=
    ⟨updated.property, OriginalScheduleUpdate.safe (coefficients k) rest ("r" ++ toString (index g k + 2))
      (squareOutput g k) (input g k) (updateOutput g k) sq.val bounds fit.squareFits fit.inputFits fit.updateFits⟩
  refine ⟨old.val,sq.val,updated.val,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← gram_exact g k, ← square_exact g k, ← update_exact g k]
    simpa only [List.append_assoc] using (gramTrace.concat squareTrace).concat updateTrace
  · exact OriginalGram.Parameterized.gram_at rest ("r" ++ toString (index g k))
      (input g k) (gramOutput g k) s
  · exact OriginalScheduleSquare.result_at (coefficients k) rest ("r" ++ toString (index g k + 1))
      (gramOutput g k) (squareOutput g k) old.val
  · exact OriginalScheduleUpdate.result_at (coefficients k) rest ("r" ++ toString (index g k + 2))
      (squareOutput g k) (input g k) (updateOutput g k) sq.val
  · intro r i outside
    exact OriginalGram.Parameterized.frame rest ("r" ++ toString (index g k))
      (input g k) (gramOutput g k) s r i (outside (gramOutput g k,16384) (by simp))
  · intro r i outside
    exact OriginalScheduleSquare.frame (coefficients k) rest ("r" ++ toString (index g k + 1))
      (gramOutput g k) (squareOutput g k) old.val r i (outside (squareOutput g k,16384) (by simp))
  · intro r i outside
    exact OriginalScheduleUpdate.frame (coefficients k) rest ("r" ++ toString (index g k + 2))
      (squareOutput g k) (input g k) (updateOutput g k) sq.val r i (outside (updateOutput g k,32768) (by simp))

#axiomsClean iteration_trace


end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalScheduleIteration
