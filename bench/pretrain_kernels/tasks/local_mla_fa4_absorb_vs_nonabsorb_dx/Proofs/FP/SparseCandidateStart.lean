import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.DenseCastCommutes
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidateOverflowPrefix.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateParameters

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateStart

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_vs_nonabsorb_wgrad
open DenseCastCommutes (DenseCast)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def cells (M : Algebra Word) (width rows : Nat) (mem : Nat → Cell Word)
    (i : Nat) : Value Word .bf16 :=
  M.cast none .real .bf16 (M.fp32Load ((mem (i / width % rows * width + i % width)).read .real))

private def keyCast (M : Algebra Word) : DenseCast 1048576 :=
  ⟨"candidate_vmul_5", "candidate_vto_copy_5", "r14_z", "r14_value", cells M 512 2048⟩

private def outputCast (M : Algebra Word) : DenseCast 524288 :=
  ⟨"candidate_vmul_6", "candidate_vto_copy_6", "r15_z", "r15_value", cells M 1024 512⟩

private theorem key_result (rest : Algebra Word) (s : State Word) :
    (ProjectionStep14.evaluate "candidate_" rest 1048576 s).val =
      DenseCastCommutes.execute (keyCast (model rest)) s := by
  simp only [ProjectionStep14.evaluate, DenseCastCommutes.execute, DenseCastCommutes.data,
    keyCast, cells]
  congr 1
  congr 1
  funext d sh n
  by_cases same : n = "r14_value" <;>
    simp [State.setReg, same] <;> rfl

private theorem output_result (rest : Algebra Word) (s : State Word) :
    (runCandidate15 rest 524288 s).val = DenseCastCommutes.execute (outputCast (model rest)) s := by
  simp only [runCandidate15, DenseCastCommutes.execute, DenseCastCommutes.data,
    outputCast, cells]
  congr 1
  congr 1
  funext d sh n
  by_cases same : n = "r15_value" <;>
    simp [State.setReg, same] <;> rfl

private theorem same_result (rest : Algebra Word) (s : State Word) :
    (ProjectionStep14.evaluate "candidate_" rest 1048576 (runCandidate15 rest 524288 s).val).val =
      (runCandidate15 rest 524288 (ProjectionStep14.evaluate "candidate_" rest 1048576 s).val).val := by
  rw [key_result, output_result, output_result, key_result]
  apply DenseCastCommutes.commute <;> (simp only [keyCast, outputCast]; decide)

private theorem splitTrace {M : Algebra Word} {b : RegionName → Nat}
    {a c : List ComputeStmt} {s t : State Word} (both : Trace M b (a ++ c) s t) :
    ∃ middle, Trace M b a s middle ∧ Trace M b c middle t := by
  have ran := both.ran
  rw [run_append] at ran
  have safe := both.safe
  rw [Safety.traceSafeList_append] at safe
  cases first : run M a s with
  | none => simp [first] at ran
  | some middle => exact ⟨middle, ⟨first, safe.1⟩, ⟨by simpa [first] using ran, safe.2 middle first⟩⟩

private theorem takeBinding {names : Renaming} {a c : List ComputeStmt}
    (both : ProgramCorrespondence names a c) (n : Nat) :
    ProgramCorrespondence names (a.take n) (c.take n) := by
  induction both generalizing n with
  | empty => simp only [List.take_nil]; exact .empty
  | cons lead _ tail =>
    cases n with
    | zero => exact .empty
    | succ n => exact .cons lead (tail n)

private abbrev front := CandidateSparsePrepare.donorBody
private abbrev bounds := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev keyBody := (front.drop 70).take 5
private abbrev outputBody := (front.drop 75).take 5

private theorem output_source :
    (widthCandidate15 524288).surfaceBody = outputBody :=
  (congrArg ComputeKernel.surfaceBody widthCandidate15_exact).trans (by rfl)

private theorem key_trace (rest : Algebra Word) (s : State Word) :
    Trace (model rest) bounds keyBody s (ProjectionStep14.evaluate "candidate_" rest 1048576 s).val := by
  change Trace (model rest) bounds
    ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 70).take 5) s _
  rw [← ProjectionStep14.candidate_source]
  exact ⟨(ProjectionStep14.evaluate "candidate_" rest 1048576 s).property,
    ProjectionStep14.safe "candidate_" rest 1048576 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩

private theorem output_trace (rest : Algebra Word) (s : State Word) :
    Trace (model rest) bounds outputBody s (runCandidate15 rest 524288 s).val := by
  rw [← output_source]
  exact ⟨(runCandidate15 rest 524288 s).property,
    safeCandidate15 rest 524288 s bounds (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩

theorem prepare (rest : Algebra Word) (s : State Word)
    (incoming : SparseCandidateParameters.Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) bounds (front.take 80) s t ∧
      SparseCandidateParameters.Prepared "candidate_" t := by
  obtain ⟨t, reordered, prepared⟩ := SparseCandidateParameters.prepare rest s incoming
  change Trace _ _ (front.take 70 ++ (outputBody ++ keyBody)) s t at reordered
  obtain ⟨middle, first, tail⟩ := splitTrace reordered
  let numeric := witnessRest rest
  have previous := (output_trace numeric middle).concat (key_trace numeric (runCandidate15 numeric 524288 middle).val)
  have final := Option.some.inj (tail.ran.symm.trans previous.ran)
  have next := (key_trace numeric middle).concat
    (output_trace numeric (ProjectionStep14.evaluate "candidate_" numeric 1048576 middle).val)
  have same := final.trans (same_result numeric middle)
  have verified := first.concat next
  have source : front.take 70 ++ (keyBody ++ outputBody) = front.take 80 := rfl
  exact ⟨t, source ▸ same.symm ▸ verified, prepared⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : SparseCandidateParameters.Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 80) s t ∧
      SparseCandidateParameters.Prepared "candidate_" (relabel CandidateOverflowPrefix.names.symm t) := by
  let names := CandidateOverflowPrefix.names
  have initial : SparseCandidateParameters.Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.wq,
      source_memory (names := names) (by decide +kernel) input.gq,
      source_memory (names := names) (by decide +kernel) input.projQ,
      source_memory (names := names) (by decide +kernel) input.wk,
      source_memory (names := names) (by decide +kernel) input.gk,
      source_memory (names := names) (by decide +kernel) input.projK,
      source_memory (names := names) (by decide +kernel) input.wo,
      source_memory (names := names) (by decide +kernel) input.tokens⟩
  obtain ⟨t, ran, words⟩ := prepare rest _ initial
  have binding := takeBinding CandidateOverflowPrefix.Block.correspondence 80
  have localSafety := CandidateOverflowPrefix.Block.bounded (model (witnessRest rest))
  have checked : VeriTile.Triton.FP.AbsorbCandidateBounds.Transfers (model (witnessRest rest))
      CandidateOverflowPrefix.former (sourceBounds names BufferBounds.bounds) (front.take 80) := by
    intro statement member state safe
    apply localSafety statement _ state safe
    have inside : statement ∈ ((front.take 256).take 80) := by simpa only [List.take_take] using member
    exact List.mem_of_mem_take inside
  have actual := CandidateOverflowPrefix.transfer (model (witnessRest rest)) _ _ s t binding checked ran
  exact ⟨relabel names t, actual, (relabel_inverse names.symm t).symm ▸ words⟩

#axiomsClean prepare
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateStart
