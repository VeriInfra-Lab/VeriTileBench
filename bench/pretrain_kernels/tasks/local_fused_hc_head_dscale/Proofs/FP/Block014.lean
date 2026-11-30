import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Block007
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage014
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage015
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage016

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active15 := written14 :: active14
def writes15 := written14 :: writes14
def active16 := written15 :: active15
def writes16 := written15 :: writes15
def active17 := written16 :: active16
def writes17 := written16 :: writes16

theorem executeBlock14 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active14 s t)
    (outsideA : FrameOriginal writes14 baseA s) (outsideB : FrameCandidate writes14 baseB t) :
    ∃ a b, Trace (model rest) bounds (original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody) t b ∧
      ReadsAgree active17 a b ∧ FrameOriginal writes17 baseA a ∧ FrameCandidate writes17 baseB b := by
  obtain ⟨a14,b14,result14⟩ := pairedStage14 rest bounds s t
    caps.vsigmoid_backward caps.vmul caps.candidate_vsigmoid_backward caps.candidate_vmul caps.vmul_4 caps.candidate_vmul_4
    (related ⟨"vsigmoid_backward","candidate_vsigmoid_backward",32768⟩ (by decide +kernel))
    (related ⟨"vmul","candidate_vmul",32768⟩ (by decide +kernel))
  have agree14 : ReadsAgree active15 a14 b14 :=
    prepend written14 active14 (by decide +kernel) (by decide +kernel) s t a14 b14
      related result14.sameResult result14.originalFrame result14.candidateFrame
  have frameA14 : FrameOriginal writes15 baseA a14 :=
    prepend_frame_original written14 writes14 baseA s a14 outsideA result14.originalFrame
  have frameB14 : FrameCandidate writes15 baseB b14 :=
    prepend_frame_candidate written14 writes14 baseB t b14 outsideB result14.candidateFrame
  obtain ⟨a15,b15,result15⟩ := pairedStage15 rest bounds a14 b14
    caps.vmul_4 caps.candidate_vmul_4 caps.vsum_3 caps.candidate_vsum_3
    (agree14 ⟨"vmul_4","candidate_vmul_4",32768⟩ (by decide +kernel))
  have agree15 : ReadsAgree active16 a15 b15 :=
    prepend written15 active15 (by decide +kernel) (by decide +kernel) a14 b14 a15 b15
      agree14 result15.sameResult result15.originalFrame result15.candidateFrame
  have frameA15 : FrameOriginal writes16 baseA a15 :=
    prepend_frame_original written15 writes15 baseA a14 a15 frameA14 result15.originalFrame
  have frameB15 : FrameCandidate writes16 baseB b15 :=
    prepend_frame_candidate written15 writes15 baseB b14 b15 frameB14 result15.candidateFrame
  obtain ⟨a16,b16,result16⟩ := pairedStage16 rest bounds a15 b15
    caps.vsum_3 caps.candidate_vsum_3 caps.out
    (agree15 ⟨"vsum_3","candidate_vsum_3",1⟩ (by decide +kernel))
  have agree16 : ReadsAgree active17 a16 b16 :=
    prepend written16 active16 (by decide +kernel) (by decide +kernel) a15 b15 a16 b16
      agree15 result16.sameResult result16.originalFrame result16.candidateFrame
  have frameA16 : FrameOriginal writes17 baseA a16 :=
    prepend_frame_original written16 writes16 baseA a15 a16 frameA15 result16.originalFrame
  have frameB16 : FrameCandidate writes17 baseB b16 :=
    prepend_frame_candidate written16 writes16 baseB b15 b16 frameB15 result16.candidateFrame
  exact ⟨a16,b16,result14.originalTrace.concat (result15.originalTrace.concat (result16.originalTrace)),
    result14.candidateTrace.concat (result15.candidateTrace.concat (result16.candidateTrace)),agree16,frameA16,frameB16⟩

#axiomsClean executeBlock14

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
