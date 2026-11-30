import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_open_fwd.Proofs.FP.OpenEnd

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7100000

def originalOpenWrites : List Window := originalPrefixWrites ++ originalOpenEndWrites
def candidateOpenWrites : List Window := candidatePrefixWrites ++ candidateOpenEndWrites

theorem open_execution {α : Type} [Inhabited α] (M : Algebra α) (exactCast : SmallFP64Cast M)
    (b : RegionName→Nat) (initial : State α)
    (originalBounds : OriginalBounds b) (candidateBounds : CandidateBounds b)
    (tailBounds : FinalBounds 5 Bool.true b)
    (count : countFlags (inputFlags initial)=2)
    (constants : ConstantWords initial)
    : ∃ u v, VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenBody initial u ∧ VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateOpenBody initial v ∧
      Frames originalOpenWrites initial u ∧ Frames candidateOpenWrites initial v ∧
      ∀ i : Fin 5, u.mem "out" i.val=v.mem "out" i.val := by
  obtain ⟨a,c,order,flags⟩ := two_flags (inputFlags initial) count
  obtain ⟨old,oldTrace,oldFrame,oldIndices⟩ := original_prefix M b initial originalBounds a c order flags
  obtain ⟨new,newTrace,newFrame,newIndices⟩ := candidate_prefix M b initial candidateBounds a c order flags

  have constOld : ConstantWords old := by
    intro j
    rw [oldFrame "constant32f19ce4c2" j.val
      (outside_of_region originalPrefixWrites _ _ (by decide))]
    exact constants j
  have constNew : ConstantWords new := by
    intro j
    rw [newFrame "constant32f19ce4c2" j.val
      (outside_of_region candidatePrefixWrites _ _ (by decide))]
    exact constants j
  obtain ⟨u,uTrace,uFrame,uWords⟩ := originalOpen_end M old a c oldIndices constOld b tailBounds exactCast
  obtain ⟨v,vTrace,vFrame,vWords⟩ := candidateOpen_end M new a c newIndices constNew b tailBounds
  refine ⟨u,v,?_,?_,oldFrame.append uFrame,newFrame.append vFrame,fun i=>(uWords i).trans (vWords i).symm⟩
  · simpa only [originalOpenBody,originalPrefixCode,originalOpenEndCode,List.append_assoc] using oldTrace.concat uTrace
  · simpa only [candidateOpenBody,candidatePrefixCode,candidateHeadCode,firstCode,secondCode,
      candidateOpenEndCode,List.append_assoc] using newTrace.concat vTrace

#axiomsClean open_execution
end
end VeriTile.Triton.FP.MTPBoundary
