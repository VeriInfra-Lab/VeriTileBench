import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Block056
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage063
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage064
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage065
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage066
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage067
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage068
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage069

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active64 := written63 :: active63
def writes64 := written63 :: writes63
def active65 := written64 :: active64
def writes65 := written64 :: writes64
def active66 := written65 :: active65
def writes66 := written65 :: writes65
def active67 := written66 :: active66
def writes67 := written66 :: writes66
def active68 := written67 :: active67
def writes68 := written67 :: writes67
def active69 := written68 :: active68
def writes69 := written68 :: writes68
def active70 := written69 :: active69
def writes70 := written69 :: writes69

theorem executeBlock63 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active63 s t)
    (outsideA : FrameOriginal writes63 baseA s) (outsideB : FrameCandidate writes63 baseB t) :
    ∃ a b, Trace (model rest) bounds (original63.surfaceBody ++ original64.surfaceBody ++ original65.surfaceBody ++ original66.surfaceBody ++ original67.surfaceBody ++ original68.surfaceBody ++ original69.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate63.surfaceBody ++ candidate64.surfaceBody ++ candidate65.surfaceBody ++ candidate66.surfaceBody ++ candidate67.surfaceBody ++ candidate68.surfaceBody ++ candidate69.surfaceBody) t b ∧
      ReadsAgree active70 a b ∧ FrameOriginal writes70 baseA a ∧ FrameCandidate writes70 baseB b := by
  obtain ⟨a63,b63,result63⟩ := pairedStage63 rest bounds s t
    caps.vto_copy_22 caps.vbmm_1 caps.candidate_vto_copy_22 caps.candidate_vbmm_1 caps.vbmm_3 caps.candidate_vbmm_3
    (related ⟨"vto_copy_22","candidate_vto_copy_22",131072⟩ (by decide +kernel))
    (related ⟨"vbmm_1","candidate_vbmm_1",262144⟩ (by decide +kernel))
  have agree63 : ReadsAgree active64 a63 b63 :=
    prepend written63 active63 (by decide +kernel) (by decide +kernel) s t a63 b63
      related result63.sameResult result63.originalFrame result63.candidateFrame
  have frameA63 : FrameOriginal writes64 baseA a63 :=
    prepend_frame_original written63 writes63 baseA s a63 outsideA result63.originalFrame
  have frameB63 : FrameCandidate writes64 baseB b63 :=
    prepend_frame_candidate written63 writes63 baseB t b63 outsideB result63.candidateFrame
  obtain ⟨a64,b64,result64⟩ := pairedStage64 rest bounds a63 b63
    caps.vcat_2 caps.candidate_vcat_2 caps.vto_copy_23 caps.candidate_vto_copy_23
    (agree63 ⟨"vcat_2","candidate_vcat_2",393216⟩ (by decide +kernel))
  have agree64 : ReadsAgree active65 a64 b64 :=
    prepend written64 active64 (by decide +kernel) (by decide +kernel) a63 b63 a64 b64
      agree63 result64.sameResult result64.originalFrame result64.candidateFrame
  have frameA64 : FrameOriginal writes65 baseA a64 :=
    prepend_frame_original written64 writes64 baseA a63 a64 frameA63 result64.originalFrame
  have frameB64 : FrameCandidate writes65 baseB b64 :=
    prepend_frame_candidate written64 writes64 baseB b63 b64 frameB63 result64.candidateFrame
  obtain ⟨a65,b65,result65⟩ := pairedStage65 rest bounds a64 b64
    caps.vcat_3 caps.candidate_vcat_3 caps.vto_copy_24 caps.candidate_vto_copy_24
    (agree64 ⟨"vcat_3","candidate_vcat_3",393216⟩ (by decide +kernel))
  have agree65 : ReadsAgree active66 a65 b65 :=
    prepend written65 active65 (by decide +kernel) (by decide +kernel) a64 b64 a65 b65
      agree64 result65.sameResult result65.originalFrame result65.candidateFrame
  have frameA65 : FrameOriginal writes66 baseA a65 :=
    prepend_frame_original written65 writes65 baseA a64 a65 frameA64 result65.originalFrame
  have frameB65 : FrameCandidate writes66 baseB b65 :=
    prepend_frame_candidate written65 writes65 baseB b64 b65 frameB64 result65.candidateFrame
  obtain ⟨a66,b66,result66⟩ := pairedStage66 rest bounds a65 b65
    caps.vto_copy_23 caps.vto_copy_24 caps.candidate_vto_copy_23 caps.candidate_vto_copy_24 caps.vbmm_4 caps.candidate_vbmm_4
    (agree65 ⟨"vto_copy_23","candidate_vto_copy_23",196608⟩ (by decide +kernel))
    (agree65 ⟨"vto_copy_24","candidate_vto_copy_24",196608⟩ (by decide +kernel))
  have agree66 : ReadsAgree active67 a66 b66 :=
    prepend written66 active66 (by decide +kernel) (by decide +kernel) a65 b65 a66 b66
      agree65 result66.sameResult result66.originalFrame result66.candidateFrame
  have frameA66 : FrameOriginal writes67 baseA a66 :=
    prepend_frame_original written66 writes66 baseA a65 a66 frameA65 result66.originalFrame
  have frameB66 : FrameCandidate writes67 baseB b66 :=
    prepend_frame_candidate written66 writes66 baseB b65 b66 frameB65 result66.candidateFrame
  obtain ⟨a67,b67,result67⟩ := pairedStage67 rest bounds a66 b66
    caps.vbmm_4 caps.candidate_vbmm_4 caps.vmul_20 caps.candidate_vmul_20
    (agree66 ⟨"vbmm_4","candidate_vbmm_4",131072⟩ (by decide +kernel))
  have agree67 : ReadsAgree active68 a67 b67 :=
    prepend written67 active67 (by decide +kernel) (by decide +kernel) a66 b66 a67 b67
      agree66 result67.sameResult result67.originalFrame result67.candidateFrame
  have frameA67 : FrameOriginal writes68 baseA a67 :=
    prepend_frame_original written67 writes67 baseA a66 a67 frameA66 result67.originalFrame
  have frameB67 : FrameCandidate writes68 baseB b67 :=
    prepend_frame_candidate written67 writes67 baseB b66 b67 frameB66 result67.candidateFrame
  obtain ⟨a68,b68,result68⟩ := pairedStage68 rest bounds a67 b67
    caps.vadd_7 caps.candidate_vadd_7
  have agree68 : ReadsAgree active69 a68 b68 :=
    prepend written68 active68 (by decide +kernel) (by decide +kernel) a67 b67 a68 b68
      agree67 result68.sameResult result68.originalFrame result68.candidateFrame
  have frameA68 : FrameOriginal writes69 baseA a68 :=
    prepend_frame_original written68 writes68 baseA a67 a68 frameA67 result68.originalFrame
  have frameB68 : FrameCandidate writes69 baseB b68 :=
    prepend_frame_candidate written68 writes68 baseB b67 b68 frameB67 result68.candidateFrame
  obtain ⟨a69,b69,result69⟩ := pairedStage69 rest bounds a68 b68
    caps.vadd_7 caps.candidate_vadd_7 caps.vsub_3 caps.candidate_vsub_3
    (agree68 ⟨"vadd_7","candidate_vadd_7",128⟩ (by decide +kernel))
  have agree69 : ReadsAgree active70 a69 b69 :=
    prepend written69 active69 (by decide +kernel) (by decide +kernel) a68 b68 a69 b69
      agree68 result69.sameResult result69.originalFrame result69.candidateFrame
  have frameA69 : FrameOriginal writes70 baseA a69 :=
    prepend_frame_original written69 writes69 baseA a68 a69 frameA68 result69.originalFrame
  have frameB69 : FrameCandidate writes70 baseB b69 :=
    prepend_frame_candidate written69 writes69 baseB b68 b69 frameB68 result69.candidateFrame
  exact ⟨a69,b69,result63.originalTrace.concat (result64.originalTrace.concat (result65.originalTrace.concat (result66.originalTrace.concat (result67.originalTrace.concat (result68.originalTrace.concat (result69.originalTrace)))))),
    result63.candidateTrace.concat (result64.candidateTrace.concat (result65.candidateTrace.concat (result66.candidateTrace.concat (result67.candidateTrace.concat (result68.candidateTrace.concat (result69.candidateTrace)))))),agree69,frameA69,frameB69⟩

#axiomsClean executeBlock63

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
