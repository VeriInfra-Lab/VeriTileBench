import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block098
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage105
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage106
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage107
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage108
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage109
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage110
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage111

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active106 := written105 :: active105
def writes106 := written105 :: writes105
def active107 := written106 :: active106
def writes107 := written106 :: writes106
def active108 := written107 :: active107
def writes108 := written107 :: writes107
def active109 := written108 :: active108
def writes109 := written108 :: writes108
def active110 := written109 :: active109
def writes110 := written109 :: writes109
def active111 := written110 :: active110
def writes111 := written110 :: writes110
def active112 := written111 :: active111
def writes112 := written111 :: writes111

theorem executeBlock105 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active105 s t)
    (outsideA : FrameOriginal writes105 baseA s) (outsideB : FrameCandidate writes105 baseB t) :
    ∃ a b, Trace (model rest) bounds (original105.surfaceBody ++ original106.surfaceBody ++ original107.surfaceBody ++ original108.surfaceBody ++ original109.surfaceBody ++ original110.surfaceBody ++ original111.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate105.surfaceBody ++ candidate106.surfaceBody ++ candidate107.surfaceBody ++ candidate108.surfaceBody ++ candidate109.surfaceBody ++ candidate110.surfaceBody ++ candidate111.surfaceBody) t b ∧
      ReadsAgree active112 a b ∧ FrameOriginal writes112 baseA a ∧ FrameCandidate writes112 baseB b := by
  obtain ⟨a105,b105,result105⟩ := pairedStage105 rest bounds s t
    caps.vadd_9 caps.vto_copy_5 caps.candidate_vadd_9 caps.candidate_vto_copy_5 caps.vbmm_15 caps.candidate_vbmm_15
    (related ⟨"vadd_9","candidate_vadd_9",393216⟩ (by decide +kernel))
    (related ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree105 : ReadsAgree active106 a105 b105 :=
    prepend written105 active105 (by decide +kernel) (by decide +kernel) s t a105 b105
      related result105.sameResult result105.originalFrame result105.candidateFrame
  have frameA105 : FrameOriginal writes106 baseA a105 :=
    prepend_frame_original written105 writes105 baseA s a105 outsideA result105.originalFrame
  have frameB105 : FrameCandidate writes106 baseB b105 :=
    prepend_frame_candidate written105 writes105 baseB t b105 outsideB result105.candidateFrame
  obtain ⟨a106,b106,result106⟩ := pairedStage106 rest bounds a105 b105
    caps.vbmm_14 caps.vbmm_15 caps.candidate_vbmm_14 caps.candidate_vbmm_15 caps.vadd_11 caps.candidate_vadd_11
    (agree105 ⟨"vbmm_14","candidate_vbmm_14",65536⟩ (by decide +kernel))
    (agree105 ⟨"vbmm_15","candidate_vbmm_15",65536⟩ (by decide +kernel))
  have agree106 : ReadsAgree active107 a106 b106 :=
    prepend written106 active106 (by decide +kernel) (by decide +kernel) a105 b105 a106 b106
      agree105 result106.sameResult result106.originalFrame result106.candidateFrame
  have frameA106 : FrameOriginal writes107 baseA a106 :=
    prepend_frame_original written106 writes106 baseA a105 a106 frameA105 result106.originalFrame
  have frameB106 : FrameCandidate writes107 baseB b106 :=
    prepend_frame_candidate written106 writes106 baseB b105 b106 frameB105 result106.candidateFrame
  obtain ⟨a107,b107,result107⟩ := pairedStage107 rest bounds a106 b106
    caps.vadd_11 caps.candidate_vadd_11 caps.vselect_backward caps.candidate_vselect_backward
    (agree106 ⟨"vadd_11","candidate_vadd_11",65536⟩ (by decide +kernel))
  have agree107 : ReadsAgree active108 a107 b107 :=
    prepend written107 active107 (by decide +kernel) (by decide +kernel) a106 b106 a107 b107
      agree106 result107.sameResult result107.originalFrame result107.candidateFrame
  have frameA107 : FrameOriginal writes108 baseA a107 :=
    prepend_frame_original written107 writes107 baseA a106 a107 frameA106 result107.originalFrame
  have frameB107 : FrameCandidate writes108 baseB b107 :=
    prepend_frame_candidate written107 writes107 baseB b106 b107 frameB106 result107.candidateFrame
  obtain ⟨a108,b108,result108⟩ := pairedStage108 rest bounds a107 b107
    caps.vsum_1 caps.candidate_vsum_1 caps.vmul_23 caps.candidate_vmul_23
    (agree107 ⟨"vsum_1","candidate_vsum_1",16384⟩ (by decide +kernel))
  have agree108 : ReadsAgree active109 a108 b108 :=
    prepend written108 active108 (by decide +kernel) (by decide +kernel) a107 b107 a108 b108
      agree107 result108.sameResult result108.originalFrame result108.candidateFrame
  have frameA108 : FrameOriginal writes109 baseA a108 :=
    prepend_frame_original written108 writes108 baseA a107 a108 frameA107 result108.originalFrame
  have frameB108 : FrameCandidate writes109 baseB b108 :=
    prepend_frame_candidate written108 writes108 baseB b107 b108 frameB107 result108.candidateFrame
  obtain ⟨a109,b109,result109⟩ := pairedStage109 rest bounds a108 b108
    caps.vsum_1 caps.candidate_vsum_1 caps.vmul_24 caps.candidate_vmul_24
    (agree108 ⟨"vsum_1","candidate_vsum_1",16384⟩ (by decide +kernel))
  have agree109 : ReadsAgree active110 a109 b109 :=
    prepend written109 active109 (by decide +kernel) (by decide +kernel) a108 b108 a109 b109
      agree108 result109.sameResult result109.originalFrame result109.candidateFrame
  have frameA109 : FrameOriginal writes110 baseA a109 :=
    prepend_frame_original written109 writes109 baseA a108 a109 frameA108 result109.originalFrame
  have frameB109 : FrameCandidate writes110 baseB b109 :=
    prepend_frame_candidate written109 writes109 baseB b108 b109 frameB108 result109.candidateFrame
  obtain ⟨a110,b110,result110⟩ := pairedStage110 rest bounds a109 b109
    caps.vsum_1 caps.candidate_vsum_1 caps.vneg caps.candidate_vneg
    (agree109 ⟨"vsum_1","candidate_vsum_1",16384⟩ (by decide +kernel))
  have agree110 : ReadsAgree active111 a110 b110 :=
    prepend written110 active110 (by decide +kernel) (by decide +kernel) a109 b109 a110 b110
      agree109 result110.sameResult result110.originalFrame result110.candidateFrame
  have frameA110 : FrameOriginal writes111 baseA a110 :=
    prepend_frame_original written110 writes110 baseA a109 a110 frameA109 result110.originalFrame
  have frameB110 : FrameCandidate writes111 baseB b110 :=
    prepend_frame_candidate written110 writes110 baseB b109 b110 frameB109 result110.candidateFrame
  obtain ⟨a111,b111,result111⟩ := pairedStage111 rest bounds a110 b110
    caps.vneg caps.candidate_vneg caps.vmul_25 caps.candidate_vmul_25
    (agree110 ⟨"vneg","candidate_vneg",8192⟩ (by decide +kernel))
  have agree111 : ReadsAgree active112 a111 b111 :=
    prepend written111 active111 (by decide +kernel) (by decide +kernel) a110 b110 a111 b111
      agree110 result111.sameResult result111.originalFrame result111.candidateFrame
  have frameA111 : FrameOriginal writes112 baseA a111 :=
    prepend_frame_original written111 writes111 baseA a110 a111 frameA110 result111.originalFrame
  have frameB111 : FrameCandidate writes112 baseB b111 :=
    prepend_frame_candidate written111 writes111 baseB b110 b111 frameB110 result111.candidateFrame
  exact ⟨a111,b111,result105.originalTrace.concat (result106.originalTrace.concat (result107.originalTrace.concat (result108.originalTrace.concat (result109.originalTrace.concat (result110.originalTrace.concat (result111.originalTrace)))))),
    result105.candidateTrace.concat (result106.candidateTrace.concat (result107.candidateTrace.concat (result108.candidateTrace.concat (result109.candidateTrace.concat (result110.candidateTrace.concat (result111.candidateTrace)))))),agree111,frameA111,frameB111⟩

#axiomsClean executeBlock105

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
