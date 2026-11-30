import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Context
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage000
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage001
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage002
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage003
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage004
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage005
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Stage006

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active1 := written0 :: active0
def writes1 := written0 :: writes0
def active2 := written1 :: active1
def writes2 := written1 :: writes1
def active3 := written2 :: active2
def writes3 := written2 :: writes2
def active4 := written3 :: active3
def writes4 := written3 :: writes3
def active5 := written4 :: active4
def writes5 := written4 :: writes4
def active6 := written5 :: active5
def writes6 := written5 :: writes5
def active7 := written6 :: active6
def writes7 := written6 :: writes6

theorem executeBlock0 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active0 s t)
    (outsideA : FrameOriginal writes0 baseA s) (outsideB : FrameCandidate writes0 baseB t) :
    ∃ a b, Trace (model rest) bounds (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody) t b ∧
      ReadsAgree active7 a b ∧ FrameOriginal writes7 baseA a ∧ FrameCandidate writes7 baseB b := by
  obtain ⟨a0,b0,result0⟩ := pairedStage0 rest bounds s t
    caps.input0 caps.vto_copy caps.candidate_vto_copy
    (related ⟨"input0","input0",67108864⟩ (by decide +kernel))
  have agree0 : ReadsAgree active1 a0 b0 :=
    prepend written0 active0 (by decide +kernel) (by decide +kernel) s t a0 b0
      related result0.sameResult result0.originalFrame result0.candidateFrame
  have frameA0 : FrameOriginal writes1 baseA a0 :=
    prepend_frame_original written0 writes0 baseA s a0 outsideA result0.originalFrame
  have frameB0 : FrameCandidate writes1 baseB b0 :=
    prepend_frame_candidate written0 writes0 baseB t b0 outsideB result0.candidateFrame
  obtain ⟨a1,b1,result1⟩ := pairedStage1 rest bounds a0 b0
    caps.vto_copy caps.candidate_vto_copy caps.vpow_1 caps.candidate_vpow_1
    (agree0 ⟨"vto_copy","candidate_vto_copy",67108864⟩ (by decide +kernel))
  have agree1 : ReadsAgree active2 a1 b1 :=
    prepend written1 active1 (by decide +kernel) (by decide +kernel) a0 b0 a1 b1
      agree0 result1.sameResult result1.originalFrame result1.candidateFrame
  have frameA1 : FrameOriginal writes2 baseA a1 :=
    prepend_frame_original written1 writes1 baseA a0 a1 frameA0 result1.originalFrame
  have frameB1 : FrameCandidate writes2 baseB b1 :=
    prepend_frame_candidate written1 writes1 baseB b0 b1 frameB0 result1.candidateFrame
  obtain ⟨a2,b2,result2⟩ := pairedStage2 rest bounds a1 b1
    caps.vpow_1 caps.candidate_vpow_1 caps.vmean caps.candidate_vmean
    (agree1 ⟨"vpow_1","candidate_vpow_1",67108864⟩ (by decide +kernel))
  have agree2 : ReadsAgree active3 a2 b2 :=
    prepend written2 active2 (by decide +kernel) (by decide +kernel) a1 b1 a2 b2
      agree1 result2.sameResult result2.originalFrame result2.candidateFrame
  have frameA2 : FrameOriginal writes3 baseA a2 :=
    prepend_frame_original written2 writes2 baseA a1 a2 frameA1 result2.originalFrame
  have frameB2 : FrameCandidate writes3 baseB b2 :=
    prepend_frame_candidate written2 writes2 baseB b1 b2 frameB1 result2.candidateFrame
  obtain ⟨a3,b3,result3⟩ := pairedStage3 rest bounds a2 b2
    caps.vmean caps.candidate_vmean caps.vadd caps.candidate_vadd
    (agree2 ⟨"vmean","candidate_vmean",8192⟩ (by decide +kernel))
  have agree3 : ReadsAgree active4 a3 b3 :=
    prepend written3 active3 (by decide +kernel) (by decide +kernel) a2 b2 a3 b3
      agree2 result3.sameResult result3.originalFrame result3.candidateFrame
  have frameA3 : FrameOriginal writes4 baseA a3 :=
    prepend_frame_original written3 writes3 baseA a2 a3 frameA2 result3.originalFrame
  have frameB3 : FrameCandidate writes4 baseB b3 :=
    prepend_frame_candidate written3 writes3 baseB b2 b3 frameB2 result3.candidateFrame
  obtain ⟨a4,b4,result4⟩ := pairedStage4 rest bounds a3 b3
    caps.vadd caps.candidate_vadd caps.vrsqrt caps.candidate_vrsqrt
    (agree3 ⟨"vadd","candidate_vadd",8192⟩ (by decide +kernel))
  have agree4 : ReadsAgree active5 a4 b4 :=
    prepend written4 active4 (by decide +kernel) (by decide +kernel) a3 b3 a4 b4
      agree3 result4.sameResult result4.originalFrame result4.candidateFrame
  have frameA4 : FrameOriginal writes5 baseA a4 :=
    prepend_frame_original written4 writes4 baseA a3 a4 frameA3 result4.originalFrame
  have frameB4 : FrameCandidate writes5 baseB b4 :=
    prepend_frame_candidate written4 writes4 baseB b3 b4 frameB3 result4.candidateFrame
  obtain ⟨a5,b5,result5⟩ := pairedStage5 rest bounds a4 b4
    caps.vto_copy caps.input1 caps.candidate_vto_copy caps.vmm caps.candidate_vmm
    (agree4 ⟨"vto_copy","candidate_vto_copy",67108864⟩ (by decide +kernel))
    (agree4 ⟨"input1","input1",65536⟩ (by decide +kernel))
  have agree5 : ReadsAgree active6 a5 b5 :=
    prepend written5 active5 (by decide +kernel) (by decide +kernel) a4 b4 a5 b5
      agree4 result5.sameResult result5.originalFrame result5.candidateFrame
  have frameA5 : FrameOriginal writes6 baseA a5 :=
    prepend_frame_original written5 writes5 baseA a4 a5 frameA4 result5.originalFrame
  have frameB5 : FrameCandidate writes6 baseB b5 :=
    prepend_frame_candidate written5 writes5 baseB b4 b5 frameB4 result5.candidateFrame
  obtain ⟨a6,b6,result6⟩ := pairedStage6 rest bounds a5 b5
    caps.vmm caps.vrsqrt caps.candidate_vmm caps.candidate_vrsqrt caps.vmul caps.candidate_vmul
    (agree5 ⟨"vmm","candidate_vmm",65536⟩ (by decide +kernel))
    (agree5 ⟨"vrsqrt","candidate_vrsqrt",8192⟩ (by decide +kernel))
  have agree6 : ReadsAgree active7 a6 b6 :=
    prepend written6 active6 (by decide +kernel) (by decide +kernel) a5 b5 a6 b6
      agree5 result6.sameResult result6.originalFrame result6.candidateFrame
  have frameA6 : FrameOriginal writes7 baseA a6 :=
    prepend_frame_original written6 writes6 baseA a5 a6 frameA5 result6.originalFrame
  have frameB6 : FrameCandidate writes7 baseB b6 :=
    prepend_frame_candidate written6 writes6 baseB b5 b6 frameB5 result6.candidateFrame
  exact ⟨a6,b6,result0.originalTrace.concat (result1.originalTrace.concat (result2.originalTrace.concat (result3.originalTrace.concat (result4.originalTrace.concat (result5.originalTrace.concat (result6.originalTrace)))))),
    result0.candidateTrace.concat (result1.candidateTrace.concat (result2.candidateTrace.concat (result3.candidateTrace.concat (result4.candidateTrace.concat (result5.candidateTrace.concat (result6.candidateTrace)))))),agree6,frameA6,frameB6⟩

#axiomsClean executeBlock0

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
