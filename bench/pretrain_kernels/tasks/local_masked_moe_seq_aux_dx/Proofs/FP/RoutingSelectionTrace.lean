import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.MaskInputs

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

structure Regions where
  sort : Sort.Regions
  zeros : RegionName
  scatter : RegionName
  present : RegionName

def originalRegions : Regions :=
  ⟨Sort.originalRegions, "vto_copy_1", "vscatter", "vto_copy_2"⟩

def candidateRegions : Regions :=
  ⟨Sort.candidateRegions, "candidate_vto_copy_1", "candidate_vscatter", "candidate_vto_copy_2"⟩

def Regions.scatterNames (regions : Regions) : Scatter.Names :=
  ⟨regions.sort.index, regions.zeros, regions.scatter⟩

structure Fits (d : Regions) (bounds : RegionName → Nat) : Prop where
  sorted : Sort.SortBounds d.sort bounds
  zeros : 512 ≤ bounds d.zeros
  scatter : 512 ≤ bounds d.scatter
  present : 512 ≤ bounds d.present
  keep_clean : d.sort.clean ≠ d.sort.value
  keep_indices : d.sort.index ≠ d.zeros

def code (d : Regions) : List ComputeStmt :=
  (Sort.valueSource 512 d.sort).surfaceBody ++
    (Sort.indexSource 512 d.sort).surfaceBody ++
      (zeroSource 512 d.zeros).surfaceBody ++
        Scatter.code d.scatterNames ++
          (presentSource 512 d.scatter d.present).surfaceBody

def writes (d : Regions) : List Window :=
  [(d.sort.value, 512), (d.sort.index, 512), (d.zeros, 512), (d.scatter, 512), (d.present, 512)]

theorem original_source : code originalRegions =
    original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++
      original12.surfaceBody ++ original13.surfaceBody := rfl

theorem candidate_source : code candidateRegions =
    candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody ++
      candidate12.surfaceBody ++ candidate13.surfaceBody := rfl

theorem single_frame {α : Type} (out : RegionName) (size : Nat) (s t : State α)
    (preserved : ∀ r off, r ≠ out ∨ size ≤ off → t.mem r off = s.mem r off) :
    Frames [(out, size)] s t :=
  fun r off outside => preserved r off (outside (out, size) (by simp))

theorem execute_selection (rest : Algebra Word) (d : Regions) (bounds : RegionName → Nat)
    (fit : Fits d bounds) (s : State Word)
    (clean : ∀ i : Fin 512, s.mem d.sort.clean i.val = Cell.mk .real (Sort.scores i)) :
    ∃ t, Trace (model rest) bounds (code d) s t ∧ Frames (writes d) s t ∧
      ∀ i : Fin 512, t.mem d.present i.val = Cell.mk .bool (selected (i.val / 16) (i.val % 16)) := by
  obtain ⟨values, valueTrace, valueFrame, _⟩ := Sort.values_exec rest d.sort bounds fit.sorted s Sort.scores
    (fun i => by rw [clean]; rfl)
  have keepsClean (i : Fin 512) :
      (values.mem d.sort.clean i.val).read .real = Sort.scores i := by
    rw [valueFrame d.sort.clean i.val (by
      intro w written
      simp only [List.mem_singleton] at written
      subst w
      exact Or.inl fit.keep_clean), clean]
    rfl
  obtain ⟨indices, indexTrace, indexFrame, indexCells⟩ :=
    Sort.indices_exec rest d.sort bounds fit.sorted values Sort.scores keepsClean
  let zeros := zeroRun rest 512 d.zeros indices
  have zeroTrace : Trace (model rest) bounds (zeroSource 512 d.zeros).surfaceBody indices zeros.val :=
    ⟨zeros.property, zero_safe rest 512 d.zeros bounds fit.zeros indices⟩
  have zeroFrame : Frames [(d.zeros, 512)] indices zeros.val :=
    single_frame d.zeros 512 indices zeros.val (zero_frame rest 512 d.zeros indices)
  have indexStill (i : Fin 512) :
      zeros.val.mem d.scatterNames.sortedIndices i.val =
        Cell.mk .int (Sort.sortedCount Sort.wordEq Sort.wordLt Sort.scores (i, PUnit.unit)) :=
    (zero_frame rest 512 d.zeros indices _ _ (Or.inl fit.keep_indices)).trans (indexCells i)
  obtain ⟨chosen, ranScatter, safeScatter, scatterCells, scatterFrame⟩ :=
    Scatter.execute d.scatterNames (model rest) bounds fit.zeros fit.sorted.indices fit.scatter zeros.val
  have scatterTrace : Trace (model rest) bounds (Scatter.code d.scatterNames) zeros.val chosen :=
    ⟨ranScatter, safeScatter⟩
  let final := presentRun rest 512 d.scatter d.present chosen
  have presentTrace :
      Trace (model rest) bounds (presentSource 512 d.scatter d.present).surfaceBody chosen final.val :=
    ⟨final.property, present_safe rest 512 d.scatter d.present bounds fit.scatter fit.present chosen⟩
  have chosenFrame : Frames [(d.scatter, 512)] zeros.val chosen :=
    single_frame d.scatter 512 zeros.val chosen scatterFrame
  have presentFrame : Frames [(d.present, 512)] chosen final.val :=
    single_frame d.present 512 chosen final.val (present_frame rest 512 d.scatter d.present chosen)
  refine ⟨final.val, valueTrace.concat (indexTrace.concat (zeroTrace.concat (scatterTrace.concat presentTrace))),
    valueFrame.append (indexFrame.append (zeroFrame.append (chosenFrame.append presentFrame))), ?_⟩
  intro i
  have exactlyChosen := scatter_mask d.scatterNames zeros.val i.val i.isLt
    (zero_value rest 512 d.zeros indices) indexStill
  have fromScatter := scatterCells i
  rw [exactlyChosen] at fromScatter
  have finalCell := present_value rest 512 d.scatter d.present chosen (Nat.le_refl _) i.val i.isLt _ fromScatter
  simpa using finalCell

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean execute_selection

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing
