import bench.pretrain_kernels.tasks.local_fused_hc_pre_y_fwd.Proofs.FP.Block007
import bench.pretrain_kernels.tasks.local_fused_hc_pre_y_fwd.Proofs.FP.Stage014

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active15 := written14 :: active14
def writes15 := written14 :: writes14

theorem executeBlock14 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active14 s t)
    (outsideA : FrameOriginal writes14 baseA s) (outsideB : FrameCandidate writes14 baseB t) :
    ∃ a b, Trace (model rest) bounds (original14.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate14.surfaceBody) t b ∧
      ReadsAgree active15 a b ∧ FrameOriginal writes15 baseA a ∧ FrameCandidate writes15 baseB b := by
  obtain ⟨a14,b14,result14⟩ := pairedStage14 rest bounds s t
    caps.vto_copy_1 caps.candidate_vto_copy_1 caps.out
    (related ⟨"vto_copy_1","candidate_vto_copy_1",16777216⟩ (by decide +kernel))
  have agree14 : ReadsAgree active15 a14 b14 :=
    prepend written14 active14 (by decide +kernel) (by decide +kernel) s t a14 b14
      related result14.sameResult result14.originalFrame result14.candidateFrame
  have frameA14 : FrameOriginal writes15 baseA a14 :=
    prepend_frame_original written14 writes14 baseA s a14 outsideA result14.originalFrame
  have frameB14 : FrameCandidate writes15 baseB b14 :=
    prepend_frame_candidate written14 writes14 baseB t b14 outsideB result14.candidateFrame
  exact ⟨a14,b14,result14.originalTrace,
    result14.candidateTrace,agree14,frameA14,frameB14⟩

#axiomsClean executeBlock14

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
