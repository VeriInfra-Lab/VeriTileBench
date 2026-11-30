import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block070
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage077
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage078
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage079
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage080
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage081
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage082
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage083

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active78 := written77 :: active77
def writes78 := written77 :: writes77
def active79 := written78 :: active78
def writes79 := written78 :: writes78
def active80 := written79 :: active79
def writes80 := written79 :: writes79
def active81 := written80 :: active80
def writes81 := written80 :: writes80
def active82 := written81 :: active81
def writes82 := written81 :: writes81
def active83 := written82 :: active82
def writes83 := written82 :: writes82
def active84 := written83 :: active83
def writes84 := written83 :: writes83

theorem executeBlock77 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active77 s t)
    (outsideA : FrameOriginal writes77 baseA s) (outsideB : FrameCandidate writes77 baseB t) :
    ∃ a b, Trace (model rest) bounds (original77.surfaceBody ++ original78.surfaceBody ++ original79.surfaceBody ++ original80.surfaceBody ++ original81.surfaceBody ++ original82.surfaceBody ++ original83.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate77.surfaceBody ++ candidate78.surfaceBody ++ candidate79.surfaceBody ++ candidate80.surfaceBody ++ candidate81.surfaceBody ++ candidate82.surfaceBody ++ candidate83.surfaceBody) t b ∧
      ReadsAgree active84 a b ∧ FrameOriginal writes84 baseA a ∧ FrameCandidate writes84 baseB b := by
  obtain ⟨a77,b77,result77⟩ := pairedStage77 rest bounds s t
    caps.vsoftmax_1 caps.vto_copy_26 caps.candidate_vsoftmax_1 caps.candidate_vto_copy_26 caps.vsoftmax_backward_data caps.candidate_vsoftmax_backward_data
    (related ⟨"vsoftmax_1","candidate_vsoftmax_1",131072⟩ (by decide +kernel))
    (related ⟨"vto_copy_26","candidate_vto_copy_26",131072⟩ (by decide +kernel))
  have agree77 : ReadsAgree active78 a77 b77 :=
    prepend written77 active77 (by decide +kernel) (by decide +kernel) s t a77 b77
      related result77.sameResult result77.originalFrame result77.candidateFrame
  have frameA77 : FrameOriginal writes78 baseA a77 :=
    prepend_frame_original written77 writes77 baseA s a77 outsideA result77.originalFrame
  have frameB77 : FrameCandidate writes78 baseB b77 :=
    prepend_frame_candidate written77 writes77 baseB t b77 outsideB result77.candidateFrame
  obtain ⟨a78,b78,result78⟩ := pairedStage78 rest bounds a77 b77
    caps.vgt_1 caps.vsoftmax_backward_data caps.candidate_vgt_1 caps.candidate_vsoftmax_backward_data caps.vmasked_fill_4 caps.candidate_vmasked_fill_4
    (agree77 ⟨"vgt_1","candidate_vgt_1",16384⟩ (by decide +kernel))
    (agree77 ⟨"vsoftmax_backward_data","candidate_vsoftmax_backward_data",131072⟩ (by decide +kernel))
  have agree78 : ReadsAgree active79 a78 b78 :=
    prepend written78 active78 (by decide +kernel) (by decide +kernel) a77 b77 a78 b78
      agree77 result78.sameResult result78.originalFrame result78.candidateFrame
  have frameA78 : FrameOriginal writes79 baseA a78 :=
    prepend_frame_original written78 writes78 baseA a77 a78 frameA77 result78.originalFrame
  have frameB78 : FrameCandidate writes79 baseB b78 :=
    prepend_frame_candidate written78 writes78 baseB b77 b78 frameB77 result78.candidateFrame
  obtain ⟨a79,b79,result79⟩ := pairedStage79 rest bounds a78 b78
    caps.vmasked_fill_4 caps.candidate_vmasked_fill_4 caps.vmul_21 caps.candidate_vmul_21
    (agree78 ⟨"vmasked_fill_4","candidate_vmasked_fill_4",131072⟩ (by decide +kernel))
  have agree79 : ReadsAgree active80 a79 b79 :=
    prepend written79 active79 (by decide +kernel) (by decide +kernel) a78 b78 a79 b79
      agree78 result79.sameResult result79.originalFrame result79.candidateFrame
  have frameA79 : FrameOriginal writes80 baseA a79 :=
    prepend_frame_original written79 writes79 baseA a78 a79 frameA78 result79.originalFrame
  have frameB79 : FrameCandidate writes80 baseB b79 :=
    prepend_frame_candidate written79 writes79 baseB b78 b79 frameB78 result79.candidateFrame
  obtain ⟨a80,b80,result80⟩ := pairedStage80 rest bounds a79 b79
    caps.vto_copy_23 caps.vmul_21 caps.candidate_vto_copy_23 caps.candidate_vmul_21 caps.vbmm_8 caps.candidate_vbmm_8
    (agree79 ⟨"vto_copy_23","candidate_vto_copy_23",196608⟩ (by decide +kernel))
    (agree79 ⟨"vmul_21","candidate_vmul_21",131072⟩ (by decide +kernel))
  have agree80 : ReadsAgree active81 a80 b80 :=
    prepend written80 active80 (by decide +kernel) (by decide +kernel) a79 b79 a80 b80
      agree79 result80.sameResult result80.originalFrame result80.candidateFrame
  have frameA80 : FrameOriginal writes81 baseA a80 :=
    prepend_frame_original written80 writes80 baseA a79 a80 frameA79 result80.originalFrame
  have frameB80 : FrameCandidate writes81 baseB b80 :=
    prepend_frame_candidate written80 writes80 baseB b79 b80 frameB79 result80.candidateFrame
  obtain ⟨a81,b81,result81⟩ := pairedStage81 rest bounds a80 b80
    caps.vmul_21 caps.vto_copy_24 caps.candidate_vmul_21 caps.candidate_vto_copy_24 caps.vbmm_9 caps.candidate_vbmm_9
    (agree80 ⟨"vmul_21","candidate_vmul_21",131072⟩ (by decide +kernel))
    (agree80 ⟨"vto_copy_24","candidate_vto_copy_24",196608⟩ (by decide +kernel))
  have agree81 : ReadsAgree active82 a81 b81 :=
    prepend written81 active81 (by decide +kernel) (by decide +kernel) a80 b80 a81 b81
      agree80 result81.sameResult result81.originalFrame result81.candidateFrame
  have frameA81 : FrameOriginal writes82 baseA a81 :=
    prepend_frame_original written81 writes81 baseA a80 a81 frameA80 result81.originalFrame
  have frameB81 : FrameCandidate writes82 baseB b81 :=
    prepend_frame_candidate written81 writes81 baseB b80 b81 frameB80 result81.candidateFrame
  obtain ⟨a82,b82,result82⟩ := pairedStage82 rest bounds a81 b81
    caps.vbmm_6 caps.candidate_vbmm_6 caps.vslice_backward caps.candidate_vslice_backward
    (agree81 ⟨"vbmm_6","candidate_vbmm_6",131072⟩ (by decide +kernel))
  have agree82 : ReadsAgree active83 a82 b82 :=
    prepend written82 active82 (by decide +kernel) (by decide +kernel) a81 b81 a82 b82
      agree81 result82.sameResult result82.originalFrame result82.candidateFrame
  have frameA82 : FrameOriginal writes83 baseA a82 :=
    prepend_frame_original written82 writes82 baseA a81 a82 frameA81 result82.originalFrame
  have frameB82 : FrameCandidate writes83 baseB b82 :=
    prepend_frame_candidate written82 writes82 baseB b81 b82 frameB81 result82.candidateFrame
  obtain ⟨a83,b83,result83⟩ := pairedStage83 rest bounds a82 b82
    caps.vbmm_8 caps.candidate_vbmm_8 caps.vto_copy_27 caps.candidate_vto_copy_27
    (agree82 ⟨"vbmm_8","candidate_vbmm_8",196608⟩ (by decide +kernel))
  have agree83 : ReadsAgree active84 a83 b83 :=
    prepend written83 active83 (by decide +kernel) (by decide +kernel) a82 b82 a83 b83
      agree82 result83.sameResult result83.originalFrame result83.candidateFrame
  have frameA83 : FrameOriginal writes84 baseA a83 :=
    prepend_frame_original written83 writes83 baseA a82 a83 frameA82 result83.originalFrame
  have frameB83 : FrameCandidate writes84 baseB b83 :=
    prepend_frame_candidate written83 writes83 baseB b82 b83 frameB82 result83.candidateFrame
  exact ⟨a83,b83,result77.originalTrace.concat (result78.originalTrace.concat (result79.originalTrace.concat (result80.originalTrace.concat (result81.originalTrace.concat (result82.originalTrace.concat (result83.originalTrace)))))),
    result77.candidateTrace.concat (result78.candidateTrace.concat (result79.candidateTrace.concat (result80.candidateTrace.concat (result81.candidateTrace.concat (result82.candidateTrace.concat (result83.candidateTrace)))))),agree83,frameA83,frameB83⟩

#axiomsClean executeBlock77

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
