import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block091
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage098
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage099
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage100
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage101
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage102
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage103
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage104

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active99 := written98 :: active98
def writes99 := written98 :: writes98
def active100 := written99 :: active99
def writes100 := written99 :: writes99
def active101 := written100 :: active100
def writes101 := written100 :: writes100
def active102 := written101 :: active101
def writes102 := written101 :: writes101
def active103 := written102 :: active102
def writes103 := written102 :: writes102
def active104 := written103 :: active103
def writes104 := written103 :: writes103
def active105 := written104 :: active104
def writes105 := written104 :: writes104

theorem executeBlock98 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active98 s t)
    (outsideA : FrameOriginal writes98 baseA s) (outsideB : FrameCandidate writes98 baseB t) :
    ∃ a b, Trace (model rest) bounds (original98.surfaceBody ++ original99.surfaceBody ++ original100.surfaceBody ++ original101.surfaceBody ++ original102.surfaceBody ++ original103.surfaceBody ++ original104.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate98.surfaceBody ++ candidate99.surfaceBody ++ candidate100.surfaceBody ++ candidate101.surfaceBody ++ candidate102.surfaceBody ++ candidate103.surfaceBody ++ candidate104.surfaceBody) t b ∧
      ReadsAgree active105 a b ∧ FrameOriginal writes105 baseA a ∧ FrameCandidate writes105 baseB b := by
  obtain ⟨a98,b98,result98⟩ := pairedStage98 rest bounds s t
    caps.vto_copy_30 caps.candidate_vto_copy_30 caps.vslice_backward_4 caps.candidate_vslice_backward_4
    (related ⟨"vto_copy_30","candidate_vto_copy_30",196608⟩ (by decide +kernel))
  have agree98 : ReadsAgree active99 a98 b98 :=
    prepend written98 active98 (by decide +kernel) (by decide +kernel) s t a98 b98
      related result98.sameResult result98.originalFrame result98.candidateFrame
  have frameA98 : FrameOriginal writes99 baseA a98 :=
    prepend_frame_original written98 writes98 baseA s a98 outsideA result98.originalFrame
  have frameB98 : FrameCandidate writes99 baseB b98 :=
    prepend_frame_candidate written98 writes98 baseB t b98 outsideB result98.candidateFrame
  obtain ⟨a99,b99,result99⟩ := pairedStage99 rest bounds a98 b98
    caps.vslice_backward_1 caps.vslice_backward_4 caps.candidate_vslice_backward_1 caps.candidate_vslice_backward_4 caps.vadd_9 caps.candidate_vadd_9
    (agree98 ⟨"vslice_backward_1","candidate_vslice_backward_1",393216⟩ (by decide +kernel))
    (agree98 ⟨"vslice_backward_4","candidate_vslice_backward_4",393216⟩ (by decide +kernel))
  have agree99 : ReadsAgree active100 a99 b99 :=
    prepend written99 active99 (by decide +kernel) (by decide +kernel) a98 b98 a99 b99
      agree98 result99.sameResult result99.originalFrame result99.candidateFrame
  have frameA99 : FrameOriginal writes100 baseA a99 :=
    prepend_frame_original written99 writes99 baseA a98 a99 frameA98 result99.originalFrame
  have frameB99 : FrameCandidate writes100 baseB b99 :=
    prepend_frame_candidate written99 writes99 baseB b98 b99 frameB98 result99.candidateFrame
  obtain ⟨a100,b100,result100⟩ := pairedStage100 rest bounds a99 b99
    caps.vbmm_13 caps.candidate_vbmm_13 caps.vto_copy_31 caps.candidate_vto_copy_31
    (agree99 ⟨"vbmm_13","candidate_vbmm_13",196608⟩ (by decide +kernel))
  have agree100 : ReadsAgree active101 a100 b100 :=
    prepend written100 active100 (by decide +kernel) (by decide +kernel) a99 b99 a100 b100
      agree99 result100.sameResult result100.originalFrame result100.candidateFrame
  have frameA100 : FrameOriginal writes101 baseA a100 :=
    prepend_frame_original written100 writes100 baseA a99 a100 frameA99 result100.originalFrame
  have frameB100 : FrameCandidate writes101 baseB b100 :=
    prepend_frame_candidate written100 writes100 baseB b99 b100 frameB99 result100.candidateFrame
  obtain ⟨a101,b101,result101⟩ := pairedStage101 rest bounds a100 b100
    caps.vto_copy_31 caps.candidate_vto_copy_31 caps.vslice_backward_5 caps.candidate_vslice_backward_5
    (agree100 ⟨"vto_copy_31","candidate_vto_copy_31",196608⟩ (by decide +kernel))
  have agree101 : ReadsAgree active102 a101 b101 :=
    prepend written101 active101 (by decide +kernel) (by decide +kernel) a100 b100 a101 b101
      agree100 result101.sameResult result101.originalFrame result101.candidateFrame
  have frameA101 : FrameOriginal writes102 baseA a101 :=
    prepend_frame_original written101 writes101 baseA a100 a101 frameA100 result101.originalFrame
  have frameB101 : FrameCandidate writes102 baseB b101 :=
    prepend_frame_candidate written101 writes101 baseB b100 b101 frameB100 result101.candidateFrame
  obtain ⟨a102,b102,result102⟩ := pairedStage102 rest bounds a101 b101
    caps.vslice_backward_2 caps.vslice_backward_5 caps.candidate_vslice_backward_2 caps.candidate_vslice_backward_5 caps.vadd_10 caps.candidate_vadd_10
    (agree101 ⟨"vslice_backward_2","candidate_vslice_backward_2",393216⟩ (by decide +kernel))
    (agree101 ⟨"vslice_backward_5","candidate_vslice_backward_5",393216⟩ (by decide +kernel))
  have agree102 : ReadsAgree active103 a102 b102 :=
    prepend written102 active102 (by decide +kernel) (by decide +kernel) a101 b101 a102 b102
      agree101 result102.sameResult result102.originalFrame result102.candidateFrame
  have frameA102 : FrameOriginal writes103 baseA a102 :=
    prepend_frame_original written102 writes102 baseA a101 a102 frameA101 result102.originalFrame
  have frameB102 : FrameCandidate writes103 baseB b102 :=
    prepend_frame_candidate written102 writes102 baseB b101 b102 frameB101 result102.candidateFrame
  obtain ⟨a103,b103,result103⟩ := pairedStage103 rest bounds a102 b102
    caps.vadd_9 caps.candidate_vadd_9 caps.vsum_1 caps.candidate_vsum_1
    (agree102 ⟨"vadd_9","candidate_vadd_9",393216⟩ (by decide +kernel))
  have agree103 : ReadsAgree active104 a103 b103 :=
    prepend written103 active103 (by decide +kernel) (by decide +kernel) a102 b102 a103 b103
      agree102 result103.sameResult result103.originalFrame result103.candidateFrame
  have frameA103 : FrameOriginal writes104 baseA a103 :=
    prepend_frame_original written103 writes103 baseA a102 a103 frameA102 result103.originalFrame
  have frameB103 : FrameCandidate writes104 baseB b103 :=
    prepend_frame_candidate written103 writes103 baseB b102 b103 frameB102 result103.candidateFrame
  obtain ⟨a104,b104,result104⟩ := pairedStage104 rest bounds a103 b103
    caps.vadd_8 caps.vto_copy_5 caps.candidate_vadd_8 caps.candidate_vto_copy_5 caps.vbmm_14 caps.candidate_vbmm_14
    (agree103 ⟨"vadd_8","candidate_vadd_8",262144⟩ (by decide +kernel))
    (agree103 ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree104 : ReadsAgree active105 a104 b104 :=
    prepend written104 active104 (by decide +kernel) (by decide +kernel) a103 b103 a104 b104
      agree103 result104.sameResult result104.originalFrame result104.candidateFrame
  have frameA104 : FrameOriginal writes105 baseA a104 :=
    prepend_frame_original written104 writes104 baseA a103 a104 frameA103 result104.originalFrame
  have frameB104 : FrameCandidate writes105 baseB b104 :=
    prepend_frame_candidate written104 writes104 baseB b103 b104 frameB103 result104.candidateFrame
  exact ⟨a104,b104,result98.originalTrace.concat (result99.originalTrace.concat (result100.originalTrace.concat (result101.originalTrace.concat (result102.originalTrace.concat (result103.originalTrace.concat (result104.originalTrace)))))),
    result98.candidateTrace.concat (result99.candidateTrace.concat (result100.candidateTrace.concat (result101.candidateTrace.concat (result102.candidateTrace.concat (result103.candidateTrace.concat (result104.candidateTrace)))))),agree104,frameA104,frameB104⟩

#axiomsClean executeBlock98

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
