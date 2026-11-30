import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateTailSource.InputGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateWrite

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open CandidateTailSource

noncomputable section
set_option maxRecDepth 29500
set_option maxHeartbeats 18500000
attribute [local irreducible] relabel

private theorem drop_correspondence {a b : List ComputeStmt} (ok : ProgramCorrespondence names a b)
    (drop : Nat) : ProgramCorrespondence names (a.drop drop) (b.drop drop) := by
  induction drop generalizing a b with
  | zero => exact ok
  | succ n ih =>
    cases ok with
    | empty => exact .empty
    | cons first tail => exact ih tail

private theorem binding :
    ProgramCorrespondence names (slice donorBody 753 104) (slice targetBody 738 104) :=
  drop_correspondence InputGradient.correspondence 3

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 753 104) := by
  have old := InputGradient.bounded M
  intro stmt member s valid
  apply old stmt _ s valid
  change stmt ∈ (slice donorBody 750 107).drop 3 at member
  exact List.mem_of_mem_drop member

private theorem source_zero (s : State Word) (old new : RegionName) (n : Nat)
    (same : names.regions old = new) (data : ZeroMemory s new n) :
    ZeroMemory (relabel names.symm s) old n := by
  intro i hi
  obtain ⟨sign, present⟩ := data i hi
  have inverse : names.symm.regions new = old := by
    change names.regions.symm new = old
    rw [← same, Equiv.symm_apply_apply]
  exact ⟨sign, (inverse ▸ relabel_mem names.symm s new i).trans present⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (key : ZeroMemory s "candidate_vcat_6" 81920)
    (query : ZeroMemory s "candidate_vcat_5" 393216)
    (saved : local_mla_fa4_nonabsorb_dx.CandidateTail.Saved (relabel names.symm s)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 738 104) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, old, observed⟩ := local_mla_fa4_nonabsorb_dx.CandidateTail.execute rest (relabel names.symm s)
    (source_zero s "candidate_vcat_6" "candidate_vcat_6" _ (by decide +kernel) key)
    (source_zero s "candidate_vcat_5" "candidate_vcat_5" _ (by decide +kernel) query) saved
  have moved := transfer (machine rest) _ _ s t binding (bounded (machine rest)) old
  have fixed : names.symm.regions "out" = "out" := by decide +kernel
  exact ⟨relabel names t, moved, (fixed ▸ relabel_mem names t "out" 0).trans observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateWrite
