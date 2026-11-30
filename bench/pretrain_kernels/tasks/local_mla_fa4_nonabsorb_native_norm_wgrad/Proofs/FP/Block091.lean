import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block084
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage091
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage092
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage093
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage094
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage095
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage096
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage097

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active92 := written91 :: active91
def writes92 := written91 :: writes91
def active93 := written92 :: active92
def writes93 := written92 :: writes92
def active94 := written93 :: active93
def writes94 := written93 :: writes93
def active95 := written94 :: active94
def writes95 := written94 :: writes94
def active96 := written95 :: active95
def writes96 := written95 :: writes95
def active97 := written96 :: active96
def writes97 := written96 :: writes96
def active98 := written97 :: active97
def writes98 := written97 :: writes97

theorem executeBlock91 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active91 s t)
    (outsideA : FrameOriginal writes91 baseA s) (outsideB : FrameCandidate writes91 baseB t) :
    ∃ a b, Trace (model rest) bounds (original91.surfaceBody ++ original92.surfaceBody ++ original93.surfaceBody ++ original94.surfaceBody ++ original95.surfaceBody ++ original96.surfaceBody ++ original97.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate91.surfaceBody ++ candidate92.surfaceBody ++ candidate93.surfaceBody ++ candidate94.surfaceBody ++ candidate95.surfaceBody ++ candidate96.surfaceBody ++ candidate97.surfaceBody) t b ∧
      ReadsAgree active98 a b ∧ FrameOriginal writes98 baseA a ∧ FrameCandidate writes98 baseB b := by
  obtain ⟨a91,b91,result91⟩ := pairedStage91 rest bounds s t
    caps.vbmm_9 caps.candidate_vbmm_9 caps.vslice_backward_2 caps.candidate_vslice_backward_2
    (related ⟨"vbmm_9","candidate_vbmm_9",131072⟩ (by decide +kernel))
  have agree91 : ReadsAgree active92 a91 b91 :=
    prepend written91 active91 (by decide +kernel) (by decide +kernel) s t a91 b91
      related result91.sameResult result91.originalFrame result91.candidateFrame
  have frameA91 : FrameOriginal writes92 baseA a91 :=
    prepend_frame_original written91 writes91 baseA s a91 outsideA result91.originalFrame
  have frameB91 : FrameCandidate writes92 baseB b91 :=
    prepend_frame_candidate written91 writes91 baseB t b91 outsideB result91.candidateFrame
  obtain ⟨a92,b92,result92⟩ := pairedStage92 rest bounds a91 b91
    caps.vslice_backward caps.vslice_backward_2 caps.candidate_vslice_backward caps.candidate_vslice_backward_2 caps.vadd_8 caps.candidate_vadd_8
    (agree91 ⟨"vslice_backward","candidate_vslice_backward",262144⟩ (by decide +kernel))
    (agree91 ⟨"vslice_backward_2","candidate_vslice_backward_2",262144⟩ (by decide +kernel))
  have agree92 : ReadsAgree active93 a92 b92 :=
    prepend written92 active92 (by decide +kernel) (by decide +kernel) a91 b91 a92 b92
      agree91 result92.sameResult result92.originalFrame result92.candidateFrame
  have frameA92 : FrameOriginal writes93 baseA a92 :=
    prepend_frame_original written92 writes92 baseA a91 a92 frameA91 result92.originalFrame
  have frameB92 : FrameCandidate writes93 baseB b92 :=
    prepend_frame_candidate written92 writes92 baseB b91 b92 frameB91 result92.candidateFrame
  obtain ⟨a93,b93,result93⟩ := pairedStage93 rest bounds a92 b92
    caps.vbmm_11 caps.candidate_vbmm_11 caps.vto_copy_30 caps.candidate_vto_copy_30
    (agree92 ⟨"vbmm_11","candidate_vbmm_11",196608⟩ (by decide +kernel))
  have agree93 : ReadsAgree active94 a93 b93 :=
    prepend written93 active93 (by decide +kernel) (by decide +kernel) a92 b92 a93 b93
      agree92 result93.sameResult result93.originalFrame result93.candidateFrame
  have frameA93 : FrameOriginal writes94 baseA a93 :=
    prepend_frame_original written93 writes93 baseA a92 a93 frameA92 result93.originalFrame
  have frameB93 : FrameCandidate writes94 baseB b93 :=
    prepend_frame_candidate written93 writes93 baseB b92 b93 frameB92 result93.candidateFrame
  obtain ⟨a94,b94,result94⟩ := pairedStage94 rest bounds a93 b93
    caps.vto_copy_30 caps.candidate_vto_copy_30 caps.vslice_backward_3 caps.candidate_vslice_backward_3
    (agree93 ⟨"vto_copy_30","candidate_vto_copy_30",196608⟩ (by decide +kernel))
  have agree94 : ReadsAgree active95 a94 b94 :=
    prepend written94 active94 (by decide +kernel) (by decide +kernel) a93 b93 a94 b94
      agree93 result94.sameResult result94.originalFrame result94.candidateFrame
  have frameA94 : FrameOriginal writes95 baseA a94 :=
    prepend_frame_original written94 writes94 baseA a93 a94 frameA93 result94.originalFrame
  have frameB94 : FrameCandidate writes95 baseB b94 :=
    prepend_frame_candidate written94 writes94 baseB b93 b94 frameB93 result94.candidateFrame
  obtain ⟨a95,b95,result95⟩ := pairedStage95 rest bounds a94 b94
    caps.vslice_backward_1 caps.vslice_backward_3 caps.candidate_vslice_backward_1 caps.candidate_vslice_backward_3 caps.vadd_9 caps.candidate_vadd_9
    (agree94 ⟨"vslice_backward_1","candidate_vslice_backward_1",393216⟩ (by decide +kernel))
    (agree94 ⟨"vslice_backward_3","candidate_vslice_backward_3",393216⟩ (by decide +kernel))
  have agree95 : ReadsAgree active96 a95 b95 :=
    prepend written95 active95 (by decide +kernel) (by decide +kernel) a94 b94 a95 b95
      agree94 result95.sameResult result95.originalFrame result95.candidateFrame
  have frameA95 : FrameOriginal writes96 baseA a95 :=
    prepend_frame_original written95 writes95 baseA a94 a95 frameA94 result95.originalFrame
  have frameB95 : FrameCandidate writes96 baseB b95 :=
    prepend_frame_candidate written95 writes95 baseB b94 b95 frameB94 result95.candidateFrame
  obtain ⟨a96,b96,result96⟩ := pairedStage96 rest bounds a95 b95
    caps.vadd_8 caps.vto_copy_5 caps.candidate_vadd_8 caps.candidate_vto_copy_5 caps.vbmm_12 caps.candidate_vbmm_12
    (agree95 ⟨"vadd_8","candidate_vadd_8",262144⟩ (by decide +kernel))
    (agree95 ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree96 : ReadsAgree active97 a96 b96 :=
    prepend written96 active96 (by decide +kernel) (by decide +kernel) a95 b95 a96 b96
      agree95 result96.sameResult result96.originalFrame result96.candidateFrame
  have frameA96 : FrameOriginal writes97 baseA a96 :=
    prepend_frame_original written96 writes96 baseA a95 a96 frameA95 result96.originalFrame
  have frameB96 : FrameCandidate writes97 baseB b96 :=
    prepend_frame_candidate written96 writes96 baseB b95 b96 frameB95 result96.candidateFrame
  obtain ⟨a97,b97,result97⟩ := pairedStage97 rest bounds a96 b96
    caps.vadd_9 caps.vto_copy_5 caps.candidate_vadd_9 caps.candidate_vto_copy_5 caps.vbmm_13 caps.candidate_vbmm_13
    (agree96 ⟨"vadd_9","candidate_vadd_9",393216⟩ (by decide +kernel))
    (agree96 ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree97 : ReadsAgree active98 a97 b97 :=
    prepend written97 active97 (by decide +kernel) (by decide +kernel) a96 b96 a97 b97
      agree96 result97.sameResult result97.originalFrame result97.candidateFrame
  have frameA97 : FrameOriginal writes98 baseA a97 :=
    prepend_frame_original written97 writes97 baseA a96 a97 frameA96 result97.originalFrame
  have frameB97 : FrameCandidate writes98 baseB b97 :=
    prepend_frame_candidate written97 writes97 baseB b96 b97 frameB96 result97.candidateFrame
  exact ⟨a97,b97,result91.originalTrace.concat (result92.originalTrace.concat (result93.originalTrace.concat (result94.originalTrace.concat (result95.originalTrace.concat (result96.originalTrace.concat (result97.originalTrace)))))),
    result91.candidateTrace.concat (result92.candidateTrace.concat (result93.candidateTrace.concat (result94.candidateTrace.concat (result95.candidateTrace.concat (result96.candidateTrace.concat (result97.candidateTrace)))))),agree97,frameA97,frameB97⟩

#axiomsClean executeBlock91

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
