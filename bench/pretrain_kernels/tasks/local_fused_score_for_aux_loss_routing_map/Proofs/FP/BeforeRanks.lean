import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Nan
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixSigmoid
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixSum
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixGuard
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.PrefixNormalize
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.Canonicalize
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected canonicalNaN quiet_literal)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Outside Agree)
open VeriTile.Triton.FP.RouterScratch (auxLeftScratch plainNan plainNanRun plainNan_safe plainNan_frame)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000

def originalPrepareCode :=
  original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++
    original4.surfaceBody ++ (original5.surfaceBody ++ original6.surfaceBody)

def candidatePrepareCode :=
  candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody

def prepareOriginalWrites : List Window :=
  [("literal_nan",1),("vsigmoid",32768),("vsum_1",256),("vadd",256),("vdiv",32768),
    ("visnan",32768),("vwhere",32768)]

def prepareCandidateWrites : List Window :=
  [("candidate_vsigmoid",32768),("candidate_vsum_1",256),("candidate_vadd",256),("candidate_vdiv",32768)]

structure Preparation (rest : Algebra Value32) (b : RegionName→Nat) (seed x y : State Value32) : Prop where
  originalTrace : Trace (selected rest) b originalPrepareCode seed x
  candidateTrace : Trace (selected rest) b candidatePrepareCode seed y
  data : ∀ j : Fin 32768, (x.mem "vwhere" j.val).read .real=canonicalNaN ((y.mem "candidate_vdiv" j.val).read .real)
  originalFrame : Frames prepareOriginalWrites seed x
  candidateFrame : Frames prepareCandidateWrites seed y

private theorem literal_exact : plainNan auxLeftScratch=original0 := rfl

attribute [local irreducible] plainNanRun in
theorem prepare (rest : Algebra Value32) (b : RegionName→Nat) (seed : State Value32)
    (origBound : ∀ p ∈ prepareOriginalWrites, p.2≤b p.1)
    (candBound : ∀ p ∈ prepareCandidateWrites, p.2≤b p.1)
    (input : 32768≤b "input0") :
    ∃ x y, Preparation rest b seed x y := by
  let nan := plainNanRun (selected rest) auxLeftScratch seed
  have tr : Trace (selected rest) b original0.surfaceBody seed nan.val := by
    rw [←literal_exact]
    refine ⟨nan.property,plainNan_safe (selected rest) auxLeftScratch seed b ?_⟩
    exact origBound ("literal_nan",1) (by simp [prepareOriginalWrites])
  have quiet : (nan.val.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32 := by
    exact congrArg (Cell.read .real) (quiet_literal rest auxLeftScratch seed)
  obtain ⟨sig⟩ := launchSigmoid rest b nan.val seed input input
    (origBound ("vsigmoid",32768) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vsigmoid",32768) (by simp [prepareCandidateWrites]))
    (fun j => plainNan_frame (selected rest) auxLeftScratch seed "input0" j.val (Or.inl (by decide)))
  obtain ⟨sum⟩ := launchSum rest b sig.left sig.right
    (origBound ("vsigmoid",32768) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vsigmoid",32768) (by simp [prepareCandidateWrites]))
    (origBound ("vsum_1",256) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vsum_1",256) (by simp [prepareCandidateWrites])) sig.writeAgreement
  obtain ⟨guard⟩ := launchGuard rest b sum.left sum.right
    (origBound ("vsum_1",256) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vsum_1",256) (by simp [prepareCandidateWrites]))
    (origBound ("vadd",256) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vadd",256) (by simp [prepareCandidateWrites])) sum.writeAgreement
  have carried : Agree 32768 guard.left guard.right "vsigmoid" "candidate_vsigmoid" :=
    guard.unchanged "vsigmoid" "candidate_vsigmoid" (by decide) (by decide) 32768
      (sum.unchanged "vsigmoid" "candidate_vsigmoid" (by decide) (by decide) 32768 sig.writeAgreement)
  obtain ⟨norm⟩ := launchNormalize rest b guard.left guard.right
    (origBound ("vsigmoid",32768) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vsigmoid",32768) (by simp [prepareCandidateWrites]))
    (origBound ("vadd",256) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vadd",256) (by simp [prepareCandidateWrites]))
    (origBound ("vdiv",32768) (by simp [prepareOriginalWrites]))
    (candBound ("candidate_vdiv",32768) (by simp [prepareCandidateWrites])) carried guard.writeAgreement
  have quietAtNormalization : (norm.left.mem "literal_nan" 0).read .real=FP.Value.qNaN .fp32 := by
    rw [norm.leftFrame "literal_nan" 0 (by simp [Outside]),guard.leftFrame "literal_nan" 0 (by simp [Outside]),
      sum.leftFrame "literal_nan" 0 (by simp [Outside]),sig.leftFrame "literal_nan" 0 (by simp [Outside])]
    exact quiet
  obtain ⟨x,cleanTrace,cleanFrame,law⟩ := canonicalize rest b norm.left
    (origBound ("vdiv",32768) (by simp [prepareOriginalWrites]))
    (origBound ("visnan",32768) (by simp [prepareOriginalWrites]))
    (origBound ("literal_nan",1) (by simp [prepareOriginalWrites]))
    (origBound ("vwhere",32768) (by simp [prepareOriginalWrites])) quietAtNormalization
  refine ⟨x,norm.right,?_,?_,?_,?_,?_⟩
  · exact tr.concat (sig.leftTrace.concat (sum.leftTrace.concat (guard.leftTrace.concat (norm.leftTrace.concat cleanTrace))))
  · exact sig.rightTrace.concat (sum.rightTrace.concat (guard.rightTrace.concat norm.rightTrace))
  · intro j
    rw [law j,norm.writeAgreement j]
  · intro r j outside
    rw [cleanFrame r j (by intro p h; apply outside p; simp [prepareOriginalWrites] at h ⊢; tauto),
      norm.leftFrame r j (by intro p h; apply outside p; simp [prepareOriginalWrites] at h ⊢; tauto),
      guard.leftFrame r j (by intro p h; apply outside p; simp [prepareOriginalWrites] at h ⊢; tauto),
      sum.leftFrame r j (by intro p h; apply outside p; simp [prepareOriginalWrites] at h ⊢; tauto),
      sig.leftFrame r j (by intro p h; apply outside p; simp [prepareOriginalWrites] at h ⊢; tauto)]
    exact plainNan_frame (selected rest) auxLeftScratch seed r j (outside ("literal_nan",1) (by simp [prepareOriginalWrites]))
  · exact sig.rightFrame.append (sum.rightFrame.append (guard.rightFrame.append norm.rightFrame))

#axiomsClean prepare
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
