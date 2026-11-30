import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Block014
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage021
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage022
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage023
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage024
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage025
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage026
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage027

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active22 := written21 :: active21
def writes22 := written21 :: writes21
def active23 := written22 :: active22
def writes23 := written22 :: writes22
def active24 := written23 :: active23
def writes24 := written23 :: writes23
def active25 := written24 :: active24
def writes25 := written24 :: writes24
def active26 := written25 :: active25
def writes26 := written25 :: writes25
def active27 := written26 :: active26
def writes27 := written26 :: writes26
def active28 := written27 :: active27
def writes28 := written27 :: writes27

theorem executeBlock21 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active21 s t)
    (outsideA : FrameOriginal writes21 baseA s) (outsideB : FrameCandidate writes21 baseB t) :
    ∃ a b, Trace (model rest) bounds (original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody) t b ∧
      ReadsAgree active28 a b ∧ FrameOriginal writes28 baseA a ∧ FrameCandidate writes28 baseB b := by
  obtain ⟨a21,b21,result21⟩ := pairedStage21 rest bounds s t
    caps.vmul_8 caps.candidate_vmul_8 caps.vslice_backward caps.candidate_vslice_backward
    (related ⟨"vmul_8","candidate_vmul_8",65536⟩ (by decide +kernel))
  have agree21 : ReadsAgree active22 a21 b21 :=
    prepend written21 active21 (by decide +kernel) (by decide +kernel) s t a21 b21
      related result21.sameResult result21.originalFrame result21.candidateFrame
  have frameA21 : FrameOriginal writes22 baseA a21 :=
    prepend_frame_original written21 writes21 baseA s a21 outsideA result21.originalFrame
  have frameB21 : FrameCandidate writes22 baseB b21 :=
    prepend_frame_candidate written21 writes21 baseB t b21 outsideB result21.candidateFrame
  obtain ⟨a22,b22,result22⟩ := pairedStage22 rest bounds a21 b21
    caps.vsum_2 caps.vsigmoid caps.candidate_vsum_2 caps.candidate_vsigmoid caps.vsigmoid_backward_1 caps.candidate_vsigmoid_backward_1
    (agree21 ⟨"vsum_2","candidate_vsum_2",65536⟩ (by decide +kernel))
    (agree21 ⟨"vsigmoid","candidate_vsigmoid",65536⟩ (by decide +kernel))
  have agree22 : ReadsAgree active23 a22 b22 :=
    prepend written22 active22 (by decide +kernel) (by decide +kernel) a21 b21 a22 b22
      agree21 result22.sameResult result22.originalFrame result22.candidateFrame
  have frameA22 : FrameOriginal writes23 baseA a22 :=
    prepend_frame_original written22 writes22 baseA a21 a22 frameA21 result22.originalFrame
  have frameB22 : FrameCandidate writes23 baseB b22 :=
    prepend_frame_candidate written22 writes22 baseB b21 b22 frameB21 result22.candidateFrame
  obtain ⟨a23,b23,result23⟩ := pairedStage23 rest bounds a22 b22
    caps.vsigmoid_backward_1 caps.input2 caps.candidate_vsigmoid_backward_1 caps.vmul_9 caps.candidate_vmul_9
    (agree22 ⟨"vsigmoid_backward_1","candidate_vsigmoid_backward_1",65536⟩ (by decide +kernel))
    (agree22 ⟨"input2","input2",2⟩ (by decide +kernel))
  have agree23 : ReadsAgree active24 a23 b23 :=
    prepend written23 active23 (by decide +kernel) (by decide +kernel) a22 b22 a23 b23
      agree22 result23.sameResult result23.originalFrame result23.candidateFrame
  have frameA23 : FrameOriginal writes24 baseA a23 :=
    prepend_frame_original written23 writes23 baseA a22 a23 frameA22 result23.originalFrame
  have frameB23 : FrameCandidate writes24 baseB b23 :=
    prepend_frame_candidate written23 writes23 baseB b22 b23 frameB22 result23.candidateFrame
  obtain ⟨a24,b24,result24⟩ := pairedStage24 rest bounds a23 b23
    caps.vmul_9 caps.candidate_vmul_9 caps.vslice_backward_1 caps.candidate_vslice_backward_1
    (agree23 ⟨"vmul_9","candidate_vmul_9",65536⟩ (by decide +kernel))
  have agree24 : ReadsAgree active25 a24 b24 :=
    prepend written24 active24 (by decide +kernel) (by decide +kernel) a23 b23 a24 b24
      agree23 result24.sameResult result24.originalFrame result24.candidateFrame
  have frameA24 : FrameOriginal writes25 baseA a24 :=
    prepend_frame_original written24 writes24 baseA a23 a24 frameA23 result24.originalFrame
  have frameB24 : FrameCandidate writes25 baseB b24 :=
    prepend_frame_candidate written24 writes24 baseB b23 b24 frameB23 result24.candidateFrame
  obtain ⟨a25,b25,result25⟩ := pairedStage25 rest bounds a24 b24
    caps.vslice_backward caps.vslice_backward_1 caps.candidate_vslice_backward caps.candidate_vslice_backward_1 caps.vadd_5 caps.candidate_vadd_5
    (agree24 ⟨"vslice_backward","candidate_vslice_backward",131072⟩ (by decide +kernel))
    (agree24 ⟨"vslice_backward_1","candidate_vslice_backward_1",131072⟩ (by decide +kernel))
  have agree25 : ReadsAgree active26 a25 b25 :=
    prepend written25 active25 (by decide +kernel) (by decide +kernel) a24 b24 a25 b25
      agree24 result25.sameResult result25.originalFrame result25.candidateFrame
  have frameA25 : FrameOriginal writes26 baseA a25 :=
    prepend_frame_original written25 writes25 baseA a24 a25 frameA24 result25.originalFrame
  have frameB25 : FrameCandidate writes26 baseB b25 :=
    prepend_frame_candidate written25 writes25 baseB b24 b25 frameB24 result25.candidateFrame
  obtain ⟨a26,b26,result26⟩ := pairedStage26 rest bounds a25 b25
    caps.vadd_5 caps.vmm caps.candidate_vadd_5 caps.candidate_vmm caps.vmul_10 caps.candidate_vmul_10
    (agree25 ⟨"vadd_5","candidate_vadd_5",131072⟩ (by decide +kernel))
    (agree25 ⟨"vmm","candidate_vmm",131072⟩ (by decide +kernel))
  have agree26 : ReadsAgree active27 a26 b26 :=
    prepend written26 active26 (by decide +kernel) (by decide +kernel) a25 b25 a26 b26
      agree25 result26.sameResult result26.originalFrame result26.candidateFrame
  have frameA26 : FrameOriginal writes27 baseA a26 :=
    prepend_frame_original written26 writes26 baseA a25 a26 frameA25 result26.originalFrame
  have frameB26 : FrameCandidate writes27 baseB b26 :=
    prepend_frame_candidate written26 writes26 baseB b25 b26 frameB25 result26.candidateFrame
  obtain ⟨a27,b27,result27⟩ := pairedStage27 rest bounds a26 b26
    caps.vadd_5 caps.vrsqrt caps.candidate_vadd_5 caps.candidate_vrsqrt caps.vmul_11 caps.candidate_vmul_11
    (agree26 ⟨"vadd_5","candidate_vadd_5",131072⟩ (by decide +kernel))
    (agree26 ⟨"vrsqrt","candidate_vrsqrt",8192⟩ (by decide +kernel))
  have agree27 : ReadsAgree active28 a27 b27 :=
    prepend written27 active27 (by decide +kernel) (by decide +kernel) a26 b26 a27 b27
      agree26 result27.sameResult result27.originalFrame result27.candidateFrame
  have frameA27 : FrameOriginal writes28 baseA a27 :=
    prepend_frame_original written27 writes27 baseA a26 a27 frameA26 result27.originalFrame
  have frameB27 : FrameCandidate writes28 baseB b27 :=
    prepend_frame_candidate written27 writes27 baseB b26 b27 frameB26 result27.candidateFrame
  exact ⟨a27,b27,result21.originalTrace.concat (result22.originalTrace.concat (result23.originalTrace.concat (result24.originalTrace.concat (result25.originalTrace.concat (result26.originalTrace.concat (result27.originalTrace)))))),
    result21.candidateTrace.concat (result22.candidateTrace.concat (result23.candidateTrace.concat (result24.candidateTrace.concat (result25.candidateTrace.concat (result26.candidateTrace.concat (result27.candidateTrace)))))),agree27,frameA27,frameB27⟩

#axiomsClean executeBlock21

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
