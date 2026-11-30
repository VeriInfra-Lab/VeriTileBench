import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block063
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage070
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage071
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage072
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage073
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage074
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage075
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage076

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active71 := written70 :: active70
def writes71 := written70 :: writes70
def active72 := written71 :: active71
def writes72 := written71 :: writes71
def active73 := written72 :: active72
def writes73 := written72 :: writes72
def active74 := written73 :: active73
def writes74 := written73 :: writes73
def active75 := written74 :: active74
def writes75 := written74 :: writes74
def active76 := written75 :: active75
def writes76 := written75 :: writes75
def active77 := written76 :: active76
def writes77 := written76 :: writes76

theorem executeBlock70 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active70 s t)
    (outsideA : FrameOriginal writes70 baseA s) (outsideB : FrameCandidate writes70 baseB t) :
    ∃ a b, Trace (model rest) bounds (original70.surfaceBody ++ original71.surfaceBody ++ original72.surfaceBody ++ original73.surfaceBody ++ original74.surfaceBody ++ original75.surfaceBody ++ original76.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate70.surfaceBody ++ candidate71.surfaceBody ++ candidate72.surfaceBody ++ candidate73.surfaceBody ++ candidate74.surfaceBody ++ candidate75.surfaceBody ++ candidate76.surfaceBody) t b ∧
      ReadsAgree active77 a b ∧ FrameOriginal writes77 baseA a ∧ FrameCandidate writes77 baseB b := by
  obtain ⟨a70,b70,result70⟩ := pairedStage70 rest bounds s t
    caps.vgt_1 caps.vmul_20 caps.candidate_vgt_1 caps.candidate_vmul_20 caps.vmasked_fill_3 caps.candidate_vmasked_fill_3
    (related ⟨"vgt_1","candidate_vgt_1",16384⟩ (by decide +kernel))
    (related ⟨"vmul_20","candidate_vmul_20",131072⟩ (by decide +kernel))
  have agree70 : ReadsAgree active71 a70 b70 :=
    prepend written70 active70 (by decide +kernel) (by decide +kernel) s t a70 b70
      related result70.sameResult result70.originalFrame result70.candidateFrame
  have frameA70 : FrameOriginal writes71 baseA a70 :=
    prepend_frame_original written70 writes70 baseA s a70 outsideA result70.originalFrame
  have frameB70 : FrameCandidate writes71 baseB b70 :=
    prepend_frame_candidate written70 writes70 baseB t b70 outsideB result70.candidateFrame
  obtain ⟨a71,b71,result71⟩ := pairedStage71 rest bounds a70 b70
    caps.vmasked_fill_3 caps.candidate_vmasked_fill_3 caps.vsoftmax_1 caps.candidate_vsoftmax_1
    (agree70 ⟨"vmasked_fill_3","candidate_vmasked_fill_3",131072⟩ (by decide +kernel))
  have agree71 : ReadsAgree active72 a71 b71 :=
    prepend written71 active71 (by decide +kernel) (by decide +kernel) a70 b70 a71 b71
      agree70 result71.sameResult result71.originalFrame result71.candidateFrame
  have frameA71 : FrameOriginal writes72 baseA a71 :=
    prepend_frame_original written71 writes71 baseA a70 a71 frameA70 result71.originalFrame
  have frameB71 : FrameCandidate writes72 baseB b71 :=
    prepend_frame_candidate written71 writes71 baseB b70 b71 frameB70 result71.candidateFrame
  obtain ⟨a72,b72,result72⟩ := pairedStage72 rest bounds a71 b71
    caps.vsoftmax_1 caps.candidate_vsoftmax_1 caps.vto_copy_26 caps.candidate_vto_copy_26
    (agree71 ⟨"vsoftmax_1","candidate_vsoftmax_1",131072⟩ (by decide +kernel))
  have agree72 : ReadsAgree active73 a72 b72 :=
    prepend written72 active72 (by decide +kernel) (by decide +kernel) a71 b71 a72 b72
      agree71 result72.sameResult result72.originalFrame result72.candidateFrame
  have frameA72 : FrameOriginal writes73 baseA a72 :=
    prepend_frame_original written72 writes72 baseA a71 a72 frameA71 result72.originalFrame
  have frameB72 : FrameCandidate writes73 baseB b72 :=
    prepend_frame_candidate written72 writes72 baseB b71 b72 frameB71 result72.candidateFrame
  obtain ⟨a73,b73,result73⟩ := pairedStage73 rest bounds a72 b72
    caps.input1 caps.vto_copy_6 caps.candidate_vto_copy_6 caps.vmm_4 caps.candidate_vmm_4
    (agree72 ⟨"input1","input1",131072⟩ (by decide +kernel))
    (agree72 ⟨"vto_copy_6","candidate_vto_copy_6",524288⟩ (by decide +kernel))
  have agree73 : ReadsAgree active74 a73 b73 :=
    prepend written73 active73 (by decide +kernel) (by decide +kernel) a72 b72 a73 b73
      agree72 result73.sameResult result73.originalFrame result73.candidateFrame
  have frameA73 : FrameOriginal writes74 baseA a73 :=
    prepend_frame_original written73 writes73 baseA a72 a73 frameA72 result73.originalFrame
  have frameB73 : FrameCandidate writes74 baseB b73 :=
    prepend_frame_candidate written73 writes73 baseB b72 b73 frameB72 result73.candidateFrame
  obtain ⟨a74,b74,result74⟩ := pairedStage74 rest bounds a73 b73
    caps.vto_copy_26 caps.vmm_4 caps.candidate_vto_copy_26 caps.candidate_vmm_4 caps.vbmm_6 caps.candidate_vbmm_6
    (agree73 ⟨"vto_copy_26","candidate_vto_copy_26",131072⟩ (by decide +kernel))
    (agree73 ⟨"vmm_4","candidate_vmm_4",262144⟩ (by decide +kernel))
  have agree74 : ReadsAgree active75 a74 b74 :=
    prepend written74 active74 (by decide +kernel) (by decide +kernel) a73 b73 a74 b74
      agree73 result74.sameResult result74.originalFrame result74.candidateFrame
  have frameA74 : FrameOriginal writes75 baseA a74 :=
    prepend_frame_original written74 writes74 baseA a73 a74 frameA73 result74.originalFrame
  have frameB74 : FrameCandidate writes75 baseB b74 :=
    prepend_frame_candidate written74 writes74 baseB b73 b74 frameB73 result74.candidateFrame
  obtain ⟨a75,b75,result75⟩ := pairedStage75 rest bounds a74 b74
    caps.vmm_4 caps.vbmm_1 caps.candidate_vmm_4 caps.candidate_vbmm_1 caps.vbmm_7 caps.candidate_vbmm_7
    (agree74 ⟨"vmm_4","candidate_vmm_4",262144⟩ (by decide +kernel))
    (agree74 ⟨"vbmm_1","candidate_vbmm_1",262144⟩ (by decide +kernel))
  have agree75 : ReadsAgree active76 a75 b75 :=
    prepend written75 active75 (by decide +kernel) (by decide +kernel) a74 b74 a75 b75
      agree74 result75.sameResult result75.originalFrame result75.candidateFrame
  have frameA75 : FrameOriginal writes76 baseA a75 :=
    prepend_frame_original written75 writes75 baseA a74 a75 frameA74 result75.originalFrame
  have frameB75 : FrameCandidate writes76 baseB b75 :=
    prepend_frame_candidate written75 writes75 baseB b74 b75 frameB74 result75.candidateFrame
  obtain ⟨a76,b76,result76⟩ := pairedStage76 rest bounds a75 b75
    caps.vbmm_7 caps.candidate_vbmm_7 caps.vto_copy_27 caps.candidate_vto_copy_27
    (agree75 ⟨"vbmm_7","candidate_vbmm_7",131072⟩ (by decide +kernel))
  have agree76 : ReadsAgree active77 a76 b76 :=
    prepend written76 active76 (by decide +kernel) (by decide +kernel) a75 b75 a76 b76
      agree75 result76.sameResult result76.originalFrame result76.candidateFrame
  have frameA76 : FrameOriginal writes77 baseA a76 :=
    prepend_frame_original written76 writes76 baseA a75 a76 frameA75 result76.originalFrame
  have frameB76 : FrameCandidate writes77 baseB b76 :=
    prepend_frame_candidate written76 writes76 baseB b75 b76 frameB75 result76.candidateFrame
  exact ⟨a76,b76,result70.originalTrace.concat (result71.originalTrace.concat (result72.originalTrace.concat (result73.originalTrace.concat (result74.originalTrace.concat (result75.originalTrace.concat (result76.originalTrace)))))),
    result70.candidateTrace.concat (result71.candidateTrace.concat (result72.candidateTrace.concat (result73.candidateTrace.concat (result74.candidateTrace.concat (result75.candidateTrace.concat (result76.candidateTrace)))))),agree76,frameA76,frameB76⟩

#axiomsClean executeBlock70

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
