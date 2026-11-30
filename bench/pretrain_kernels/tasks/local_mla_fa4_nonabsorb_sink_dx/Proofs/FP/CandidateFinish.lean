import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateRemainderSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateFinish

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open CandidateRemainderSource

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 25000000
attribute [local irreducible] relabel

private theorem dropping {a b : List ComputeStmt} (binding : ProgramCorrespondence names a b)
    (offset : Nat) : ProgramCorrespondence names (a.drop offset) (b.drop offset) := by
  induction offset generalizing a b with
  | zero => exact binding
  | succ n ih =>
    cases binding with
    | empty => exact .empty
    | cons _ tail => exact ih tail

private theorem same_code :
    ProgramCorrespondence names (slice donorBody 493 349) (slice targetBody 533 349) :=
  dropping Block.correspondence 16

private theorem same_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 493 349) := by
  have inherited := Block.bounded M
  intro stmt member s valid
  apply inherited stmt _ s valid
  change stmt ∈ (slice donorBody 477 365).drop 16 at member
  exact List.mem_of_mem_drop member

open local_mla_fa4_nonabsorb_dx

theorem execute (rest : Algebra Word) (s : State Word)
    (placed : CandidatePlacement.Placed (relabel names.symm s))
    (earlier : CandidateEarlier.Result (relabel names.symm s))
    (saved : CandidateExecution.Saved (relabel names.symm s)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 533 349) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, numerical, value⟩ := CandidateExecution.finish rest (relabel names.symm s) placed earlier saved
  have moved := transfer (machine rest) _ _ s t same_code (same_bounds (machine rest)) numerical
  have output : names.regions "out" = "out" := by decide +kernel
  refine ⟨relabel names t, moved, ?_⟩
  conv_lhs => rw [← output, relabel_mem]
  exact value

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateFinish
