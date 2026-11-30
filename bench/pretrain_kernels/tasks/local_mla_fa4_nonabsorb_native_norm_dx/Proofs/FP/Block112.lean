import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block105
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage112
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage113
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage114
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage115
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage116
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage117
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage118

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active113 := written112 :: active112
def writes113 := written112 :: writes112
def active114 := written113 :: active113
def writes114 := written113 :: writes113
def active115 := written114 :: active114
def writes115 := written114 :: writes114
def active116 := written115 :: active115
def writes116 := written115 :: writes115
def active117 := written116 :: active116
def writes117 := written116 :: writes116
def active118 := written117 :: active117
def writes118 := written117 :: writes117
def active119 := written118 :: active118
def writes119 := written118 :: writes118

theorem executeBlock112 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active112 s t)
    (outsideA : FrameOriginal writes112 baseA s) (outsideB : FrameCandidate writes112 baseB t) :
    ∃ a b, Trace (model rest) bounds (original112.surfaceBody ++ original113.surfaceBody ++ original114.surfaceBody ++ original115.surfaceBody ++ original116.surfaceBody ++ original117.surfaceBody ++ original118.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate112.surfaceBody ++ candidate113.surfaceBody ++ candidate114.surfaceBody ++ candidate115.surfaceBody ++ candidate116.surfaceBody ++ candidate117.surfaceBody ++ candidate118.surfaceBody) t b ∧
      ReadsAgree active119 a b ∧ FrameOriginal writes119 baseA a ∧ FrameCandidate writes119 baseB b := by
  obtain ⟨a112,b112,result112⟩ := pairedStage112 rest bounds s t
    caps.vmul_24 caps.vmul_25 caps.candidate_vmul_24 caps.candidate_vmul_25 caps.vadd_12 caps.candidate_vadd_12
    (related ⟨"vmul_24","candidate_vmul_24",8192⟩ (by decide +kernel))
    (related ⟨"vmul_25","candidate_vmul_25",8192⟩ (by decide +kernel))
  have agree112 : ReadsAgree active113 a112 b112 :=
    prepend written112 active112 (by decide +kernel) (by decide +kernel) s t a112 b112
      related result112.sameResult result112.originalFrame result112.candidateFrame
  have frameA112 : FrameOriginal writes113 baseA a112 :=
    prepend_frame_original written112 writes112 baseA s a112 outsideA result112.originalFrame
  have frameB112 : FrameCandidate writes113 baseB b112 :=
    prepend_frame_candidate written112 writes112 baseB t b112 outsideB result112.candidateFrame
  obtain ⟨a113,b113,result113⟩ := pairedStage113 rest bounds a112 b112
    caps.vsum_1 caps.candidate_vsum_1 caps.vmul_26 caps.candidate_vmul_26
    (agree112 ⟨"vsum_1","candidate_vsum_1",16384⟩ (by decide +kernel))
  have agree113 : ReadsAgree active114 a113 b113 :=
    prepend written113 active113 (by decide +kernel) (by decide +kernel) a112 b112 a113 b113
      agree112 result113.sameResult result113.originalFrame result113.candidateFrame
  have frameA113 : FrameOriginal writes114 baseA a113 :=
    prepend_frame_original written113 writes113 baseA a112 a113 frameA112 result113.originalFrame
  have frameB113 : FrameCandidate writes114 baseB b113 :=
    prepend_frame_candidate written113 writes113 baseB b112 b113 frameB112 result113.candidateFrame
  obtain ⟨a114,b114,result114⟩ := pairedStage114 rest bounds a113 b113
    caps.vmul_23 caps.vmul_26 caps.candidate_vmul_23 caps.candidate_vmul_26 caps.vadd_13 caps.candidate_vadd_13
    (agree113 ⟨"vmul_23","candidate_vmul_23",8192⟩ (by decide +kernel))
    (agree113 ⟨"vmul_26","candidate_vmul_26",8192⟩ (by decide +kernel))
  have agree114 : ReadsAgree active115 a114 b114 :=
    prepend written114 active114 (by decide +kernel) (by decide +kernel) a113 b113 a114 b114
      agree113 result114.sameResult result114.originalFrame result114.candidateFrame
  have frameA114 : FrameOriginal writes115 baseA a114 :=
    prepend_frame_original written114 writes114 baseA a113 a114 frameA113 result114.originalFrame
  have frameB114 : FrameCandidate writes115 baseB b114 :=
    prepend_frame_candidate written114 writes114 baseB b113 b114 frameB113 result114.candidateFrame
  obtain ⟨a115,b115,result115⟩ := pairedStage115 rest bounds a114 b114
    caps.vadd_10 caps.candidate_vadd_10 caps.vmul_27 caps.candidate_vmul_27
    (agree114 ⟨"vadd_10","candidate_vadd_10",393216⟩ (by decide +kernel))
  have agree115 : ReadsAgree active116 a115 b115 :=
    prepend written115 active115 (by decide +kernel) (by decide +kernel) a114 b114 a115 b115
      agree114 result115.sameResult result115.originalFrame result115.candidateFrame
  have frameA115 : FrameOriginal writes116 baseA a115 :=
    prepend_frame_original written115 writes115 baseA a114 a115 frameA114 result115.originalFrame
  have frameB115 : FrameCandidate writes116 baseB b115 :=
    prepend_frame_candidate written115 writes115 baseB b114 b115 frameB114 result115.candidateFrame
  obtain ⟨a116,b116,result116⟩ := pairedStage116 rest bounds a115 b115
    caps.vadd_10 caps.candidate_vadd_10 caps.vmul_28 caps.candidate_vmul_28
    (agree115 ⟨"vadd_10","candidate_vadd_10",393216⟩ (by decide +kernel))
  have agree116 : ReadsAgree active117 a116 b116 :=
    prepend written116 active116 (by decide +kernel) (by decide +kernel) a115 b115 a116 b116
      agree115 result116.sameResult result116.originalFrame result116.candidateFrame
  have frameA116 : FrameOriginal writes117 baseA a116 :=
    prepend_frame_original written116 writes116 baseA a115 a116 frameA115 result116.originalFrame
  have frameB116 : FrameCandidate writes117 baseB b116 :=
    prepend_frame_candidate written116 writes116 baseB b115 b116 frameB115 result116.candidateFrame
  obtain ⟨a117,b117,result117⟩ := pairedStage117 rest bounds a116 b116
    caps.vadd_10 caps.candidate_vadd_10 caps.vneg_1 caps.candidate_vneg_1
    (agree116 ⟨"vadd_10","candidate_vadd_10",393216⟩ (by decide +kernel))
  have agree117 : ReadsAgree active118 a117 b117 :=
    prepend written117 active117 (by decide +kernel) (by decide +kernel) a116 b116 a117 b117
      agree116 result117.sameResult result117.originalFrame result117.candidateFrame
  have frameA117 : FrameOriginal writes118 baseA a117 :=
    prepend_frame_original written117 writes117 baseA a116 a117 frameA116 result117.originalFrame
  have frameB117 : FrameCandidate writes118 baseB b117 :=
    prepend_frame_candidate written117 writes117 baseB b116 b117 frameB116 result117.candidateFrame
  obtain ⟨a118,b118,result118⟩ := pairedStage118 rest bounds a117 b117
    caps.vneg_1 caps.candidate_vneg_1 caps.vmul_29 caps.candidate_vmul_29
    (agree117 ⟨"vneg_1","candidate_vneg_1",65536⟩ (by decide +kernel))
  have agree118 : ReadsAgree active119 a118 b118 :=
    prepend written118 active118 (by decide +kernel) (by decide +kernel) a117 b117 a118 b118
      agree117 result118.sameResult result118.originalFrame result118.candidateFrame
  have frameA118 : FrameOriginal writes119 baseA a118 :=
    prepend_frame_original written118 writes118 baseA a117 a118 frameA117 result118.originalFrame
  have frameB118 : FrameCandidate writes119 baseB b118 :=
    prepend_frame_candidate written118 writes118 baseB b117 b118 frameB117 result118.candidateFrame
  exact ⟨a118,b118,result112.originalTrace.concat (result113.originalTrace.concat (result114.originalTrace.concat (result115.originalTrace.concat (result116.originalTrace.concat (result117.originalTrace.concat (result118.originalTrace)))))),
    result112.candidateTrace.concat (result113.candidateTrace.concat (result114.candidateTrace.concat (result115.candidateTrace.concat (result116.candidateTrace.concat (result117.candidateTrace.concat (result118.candidateTrace)))))),agree118,frameA118,frameB118⟩

#axiomsClean executeBlock112

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
