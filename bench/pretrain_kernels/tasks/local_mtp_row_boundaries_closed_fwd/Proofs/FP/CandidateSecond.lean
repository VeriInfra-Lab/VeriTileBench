import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CandidateHead
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseMasks
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.SecondExecution

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7300000

def secondCode := candidateChooseSecondCount.surfaceBody ++ candidateSecondFlag.surfaceBody ++ candidateSecondPosition.surfaceBody ++ candidateSecondSum.surfaceBody
def secondWrites : List Window := [("candidate_veq_2",127),("candidate_vbitwise_and_1",127),("candidate_vwhere_1",127),("candidate_vsum_2",1)]

attribute [local irreducible] scanPrefix positionPrefix
attribute [local irreducible] candidateChooseSecondCountRun candidateSecondFlagRun candidateSecondPositionRun

theorem second_position {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat)
    (s : State α) (flags : Lane→Bool) (words : ScanWords s flags)
    (input : 127≤b "candidate_veq") (scan : 127≤b "candidate_vcumsum")
    (chosen : 127≤b "candidate_veq_2") (selected : 127≤b "candidate_vbitwise_and_1")
    (written : 127≤b "candidate_vwhere_1") (total : 1≤b "candidate_vsum_2") :
    ∃ u, VeriTile.Triton.FP.StableTopKScratch.Trace M b secondCode s u ∧ Frames secondWrites s u ∧
      u.mem "candidate_vsum_2" 0=Cell.mk .int (Int.ofNat (positionPrefix flags 2 127)) := by
  let first := candidateChooseSecondCountRun 127 M s
  let second := candidateSecondFlagRun 127 M first.val
  let third := candidateSecondPositionRun 127 M second.val
  have firstTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateChooseSecondCount.surfaceBody s first.val :=
    ⟨first.property,candidateChooseSecondCount_safe 127 M s b chosen scan⟩
  have secondTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateSecondFlag.surfaceBody first.val second.val :=
    ⟨second.property,candidateSecondFlag_safe 127 M first.val b selected input chosen⟩
  have thirdTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateSecondPosition.surfaceBody second.val third.val :=
    ⟨third.property,candidateSecondPosition_safe 127 M second.val b written selected⟩
  have picks (i : Lane) : (third.val.mem "candidate_vwhere_1" i.val).read .int=Int.ofNat (selectPosition flags i 2) := by
    rw [candidateSecondPosition_cell 127 M second.val i,candidateSecondFlag_cell 127 M first.val i,
      candidateChooseSecondCount_cell 127 M s i,candidateChooseSecondCount_frame 127 M s "candidate_veq" i.val (Or.inl (by decide))]
    simp only [Cell.read_same, words.1 i, words.2 i, selectPosition, Bool.and_eq_true]
    by_cases flagOn : flags i = Bool.true <;> by_cases sel : scanPrefix flags i 127=2 <;>
      simp [flagOn, sel, Int.ofNat_eq_natCast]
    all_goals first
      | exact Int.add_comm 1 (Int.ofNat i.val)
      | intro eq
        exact (sel (Int.ofNat_inj.mp eq)).elim
  obtain ⟨u,sumTrace,sumFrame,sumWord⟩ := secondSum_executes 1 (by decide) M third.val flags b picks written total
  have f1 : Frames [("candidate_veq_2",127)] s first.val := one_write _ _ (candidateChooseSecondCount_frame 127 M s)
  have f2 : Frames [("candidate_vbitwise_and_1",127)] first.val second.val := one_write _ _ (candidateSecondFlag_frame 127 M first.val)
  have f3 : Frames [("candidate_vwhere_1",127)] second.val third.val := one_write _ _ (candidateSecondPosition_frame 127 M second.val)
  exact ⟨u,firstTrace.concat (secondTrace.concat (thirdTrace.concat sumTrace)),
    f1.append (f2.append (f3.append sumFrame)),sumWord 0⟩

#axiomsClean second_position

end
end VeriTile.Triton.FP.MTPBoundary
