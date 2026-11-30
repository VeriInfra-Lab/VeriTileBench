import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedGather
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedTotal
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedGuardedTotal
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedNormalized
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedWeighted
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedScatter
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedOutput
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.Selection
namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch
open StableTopKScratch (Trace Frames Window SharedWrite)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

def finishOriginal :=
  (plainGathered originalScratch).surfaceBody ++
  (plainTotal originalScratch).surfaceBody ++
  (plainGuardedTotal originalScratch).surfaceBody ++
  (plainNormalized originalScratch).surfaceBody ++
  (plainWeighted originalScratch).surfaceBody ++
  (plainScattered originalScratch).surfaceBody ++
  (plainOutput originalScratch).surfaceBody

def finishCandidate :=
  (fusedGathered fusedScratch).surfaceBody ++
  (fusedTotal fusedScratch).surfaceBody ++
  (fusedGuardedTotal fusedScratch).surfaceBody ++
  (fusedNormalized fusedScratch).surfaceBody ++
  (fusedWeighted fusedScratch).surfaceBody ++
  (fusedScattered fusedScratch).surfaceBody ++
  (fusedOutput fusedScratch).surfaceBody

def finishWrites (p : Scratch) : List Window := [
  (p.gathered,1536),
  (p.total,256),
  (p.guardedTotal,256),
  (p.normalized,1536),
  (p.weighted,1536),
  (p.scattered,32768),
  ("out",32768)]

structure Completion (rest : Algebra Value32) (b : RegionName→Nat) (s t x y : State Value32) : Prop where
  reference : Trace (selected rest) b finishOriginal s x
  candidate : Trace (selected rest) b finishCandidate t y
  output : Agree 32768 x y "out" "out"
  originalFrame : Frames (finishWrites originalScratch) s x
  candidateFrame : Frames (finishWrites fusedScratch) t y

theorem finish (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lb : Bounds Bool.false originalScratch b) (rb : Bounds Bool.false fusedScratch b)
    (scores : Agree 32768 s t originalScratch.sigmoid fusedScratch.sigmoid)
    (indices : Agree 32768 s t originalScratch.sortedIndex fusedScratch.sortedIndex) :
    ∃ x y, Completion rest b s t x y := by
  let model := backend rest
  obtain ⟨a⟩ := mixedGather_pair model numberEq numberLt originalScratch fusedScratch b lb rb s t
    scores indices
  obtain ⟨b1⟩ := mixedTotal_pair model numberEq numberLt originalScratch fusedScratch b lb rb a.left a.right
    a.writeAgreement
  obtain ⟨c⟩ := mixedGuardedTotal_pair model numberEq numberLt originalScratch fusedScratch b lb rb b1.left b1.right
    b1.writeAgreement
  have g1 := b1.unchanged originalScratch.gathered fusedScratch.gathered (by decide) (by decide) 1536 a.writeAgreement
  have gathered := c.unchanged originalScratch.gathered fusedScratch.gathered (by decide) (by decide) 1536 g1
  obtain ⟨d⟩ := mixedNormalized_pair model numberEq numberLt originalScratch fusedScratch b lb rb c.left c.right
    gathered c.writeAgreement
  obtain ⟨e⟩ := mixedWeighted_pair model numberEq numberLt originalScratch fusedScratch b lb rb d.left d.right
    d.writeAgreement
  have ai := a.unchanged originalScratch.sortedIndex fusedScratch.sortedIndex (by decide) (by decide) 32768 indices
  have bi := b1.unchanged originalScratch.sortedIndex fusedScratch.sortedIndex (by decide) (by decide) 32768 ai
  have ci := c.unchanged originalScratch.sortedIndex fusedScratch.sortedIndex (by decide) (by decide) 32768 bi
  have di := d.unchanged originalScratch.sortedIndex fusedScratch.sortedIndex (by decide) (by decide) 32768 ci
  have rank := e.unchanged originalScratch.sortedIndex fusedScratch.sortedIndex (by decide) (by decide) 32768 di
  obtain ⟨f⟩ := mixedScatter_pair model numberEq numberLt originalScratch fusedScratch b lb rb e.left e.right
    rank e.writeAgreement
  obtain ⟨g⟩ := mixedOutput_pair model numberEq numberLt originalScratch fusedScratch b lb rb f.left f.right
    f.writeAgreement
  refine ⟨g.left,g.right,?_,?_,g.writeAgreement,?_,?_⟩
  · exact a.leftTrace.concat (b1.leftTrace.concat (c.leftTrace.concat (d.leftTrace.concat (e.leftTrace.concat (f.leftTrace.concat (g.leftTrace))))))
  · exact a.rightTrace.concat (b1.rightTrace.concat (c.rightTrace.concat (d.rightTrace.concat (e.rightTrace.concat (f.rightTrace.concat (g.rightTrace))))))
  · exact a.leftFrame.append (b1.leftFrame.append (c.leftFrame.append (d.leftFrame.append (e.leftFrame.append (f.leftFrame.append (g.leftFrame))))))
  · exact a.rightFrame.append (b1.rightFrame.append (c.rightFrame.append (d.rightFrame.append (e.rightFrame.append (f.rightFrame.append (g.rightFrame))))))


#axiomsClean finish
end
end VeriTile.Triton.FP.FusedRoute.Exact
