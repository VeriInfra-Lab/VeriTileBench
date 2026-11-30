import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CandidateHead
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseMasks
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.FirstExecution

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7300000

def firstCode := candidateChooseFirstCount.surfaceBody ++ candidateFirstFlag.surfaceBody ++ candidateFirstPosition.surfaceBody ++ candidateFirstSum.surfaceBody
def firstWrites : List Window := [("candidate_veq_1",127),("candidate_vbitwise_and",127),("candidate_vwhere",127),("candidate_vsum_1",1)]

attribute [local irreducible] scanPrefix positionPrefix
attribute [local irreducible] candidateChooseFirstCountRun candidateFirstFlagRun candidateFirstPositionRun

theorem first_position {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat)
    (s : State α) (flags : Lane→Bool) (words : ScanWords s flags)
    (input : 127≤b "candidate_veq") (scan : 127≤b "candidate_vcumsum")
    (chosen : 127≤b "candidate_veq_1") (selected : 127≤b "candidate_vbitwise_and")
    (written : 127≤b "candidate_vwhere") (total : 1≤b "candidate_vsum_1") :
    ∃ u, VeriTile.Triton.FP.StableTopKScratch.Trace M b firstCode s u ∧ Frames firstWrites s u ∧
      u.mem "candidate_vsum_1" 0=Cell.mk .int (Int.ofNat (positionPrefix flags 1 127)) := by
  let first := candidateChooseFirstCountRun 127 M s
  let second := candidateFirstFlagRun 127 M first.val
  let third := candidateFirstPositionRun 127 M second.val
  have firstTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateChooseFirstCount.surfaceBody s first.val :=
    ⟨first.property,candidateChooseFirstCount_safe 127 M s b chosen scan⟩
  have secondTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateFirstFlag.surfaceBody first.val second.val :=
    ⟨second.property,candidateFirstFlag_safe 127 M first.val b selected input chosen⟩
  have thirdTrace : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateFirstPosition.surfaceBody second.val third.val :=
    ⟨third.property,candidateFirstPosition_safe 127 M second.val b written selected⟩
  have picks (i : Lane) : (third.val.mem "candidate_vwhere" i.val).read .int=Int.ofNat (selectPosition flags i 1) := by
    rw [candidateFirstPosition_cell 127 M second.val i,candidateFirstFlag_cell 127 M first.val i,
      candidateChooseFirstCount_cell 127 M s i,candidateChooseFirstCount_frame 127 M s "candidate_veq" i.val (Or.inl (by decide))]
    simp only [Cell.read_same, words.1 i, words.2 i, selectPosition, Bool.and_eq_true]
    by_cases flagOn : flags i = Bool.true <;> by_cases sel : scanPrefix flags i 127=1 <;>
      simp [flagOn, sel, Int.ofNat_eq_natCast]
    all_goals first
      | exact Int.add_comm 1 (Int.ofNat i.val)
      | intro eq
        exact (sel (Int.ofNat_inj.mp eq)).elim
  obtain ⟨u,sumTrace,sumFrame,sumWord⟩ := firstSum_executes 1 (by decide) M third.val flags b picks written total
  have f1 : Frames [("candidate_veq_1",127)] s first.val := one_write _ _ (candidateChooseFirstCount_frame 127 M s)
  have f2 : Frames [("candidate_vbitwise_and",127)] first.val second.val := one_write _ _ (candidateFirstFlag_frame 127 M first.val)
  have f3 : Frames [("candidate_vwhere",127)] second.val third.val := one_write _ _ (candidateFirstPosition_frame 127 M second.val)
  exact ⟨u,firstTrace.concat (secondTrace.concat (thirdTrace.concat sumTrace)),
    f1.append (f2.append (f3.append sumFrame)),sumWord 0⟩

#axiomsClean first_position

end
end VeriTile.Triton.FP.MTPBoundary
