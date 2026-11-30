import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedEnd

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7100000

def originalClosedWrites : List Window := originalPrefixWrites ++ originalClosedEndWrites
def candidateClosedWrites : List Window := candidatePrefixWrites ++ candidateClosedEndWrites

theorem closed_execution {α : Type} [Inhabited α] (M : Algebra α) (exactCast : SmallFP64Cast M)
    (b : RegionName→Nat) (initial : State α)
    (originalBounds : OriginalBounds b) (candidateBounds : CandidateBounds b)
    (tailBounds : FinalBounds 4 Bool.false b)
    (count : countFlags (inputFlags initial)=2)
    : ∃ u v, VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedBody initial u ∧ VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateClosedBody initial v ∧
      Frames originalClosedWrites initial u ∧ Frames candidateClosedWrites initial v ∧
      ∀ i : Fin 4, u.mem "out" i.val=v.mem "out" i.val := by
  obtain ⟨a,c,order,flags⟩ := two_flags (inputFlags initial) count
  obtain ⟨old,oldTrace,oldFrame,oldIndices⟩ := original_prefix M b initial originalBounds a c order flags
  obtain ⟨new,newTrace,newFrame,newIndices⟩ := candidate_prefix M b initial candidateBounds a c order flags
  obtain ⟨u,uTrace,uFrame,uWords⟩ := originalClosed_end M old a c oldIndices b tailBounds exactCast
  obtain ⟨v,vTrace,vFrame,vWords⟩ := candidateClosed_end M new a c newIndices b tailBounds
  refine ⟨u,v,?_,?_,oldFrame.append uFrame,newFrame.append vFrame,fun i=>(uWords i).trans (vWords i).symm⟩
  · simpa only [originalClosedBody,originalPrefixCode,originalClosedEndCode,List.append_assoc] using oldTrace.concat uTrace
  · simpa only [candidateClosedBody,candidatePrefixCode,candidateHeadCode,firstCode,secondCode,
      candidateClosedEndCode,List.append_assoc] using newTrace.concat vTrace

#axiomsClean closed_execution
end
end VeriTile.Triton.FP.MTPBoundary
