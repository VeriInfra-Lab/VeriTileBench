import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Block014
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Stage021
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Stage022
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Stage023
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Stage024

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase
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

theorem executeBlock21 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active21 s t)
    (outsideA : FrameOriginal writes21 baseA s) (outsideB : FrameCandidate writes21 baseB t) :
    ∃ a b, Trace (model rest) bounds (original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody) t b ∧
      ReadsAgree active25 a b ∧ FrameOriginal writes25 baseA a ∧ FrameCandidate writes25 baseB b := by
  obtain ⟨a21,b21,result21⟩ := pairedStage21 rest bounds s t
    caps.vsigmoid_backward_1 caps.candidate_vsigmoid_backward_1 caps.vsum_4 caps.candidate_vsum_4
    (related ⟨"vsigmoid_backward_1","candidate_vsigmoid_backward_1",32768⟩ (by decide +kernel))
  have agree21 : ReadsAgree active22 a21 b21 :=
    prepend written21 active21 (by decide +kernel) (by decide +kernel) s t a21 b21
      related result21.sameResult result21.originalFrame result21.candidateFrame
  have frameA21 : FrameOriginal writes22 baseA a21 :=
    prepend_frame_original written21 writes21 baseA s a21 outsideA result21.originalFrame
  have frameB21 : FrameCandidate writes22 baseB b21 :=
    prepend_frame_candidate written21 writes21 baseB t b21 outsideB result21.candidateFrame
  obtain ⟨a22,b22,result22⟩ := pairedStage22 rest bounds a21 b21
    caps.vsum_4 caps.candidate_vsum_4 caps.vslice_backward_1 caps.candidate_vslice_backward_1
    (agree21 ⟨"vsum_4","candidate_vsum_4",4⟩ (by decide +kernel))
  have agree22 : ReadsAgree active23 a22 b22 :=
    prepend written22 active22 (by decide +kernel) (by decide +kernel) a21 b21 a22 b22
      agree21 result22.sameResult result22.originalFrame result22.candidateFrame
  have frameA22 : FrameOriginal writes23 baseA a22 :=
    prepend_frame_original written22 writes22 baseA a21 a22 frameA21 result22.originalFrame
  have frameB22 : FrameCandidate writes23 baseB b22 :=
    prepend_frame_candidate written22 writes22 baseB b21 b22 frameB21 result22.candidateFrame
  obtain ⟨a23,b23,result23⟩ := pairedStage23 rest bounds a22 b22
    caps.vslice_backward caps.vslice_backward_1 caps.candidate_vslice_backward caps.candidate_vslice_backward_1 caps.vadd_5 caps.candidate_vadd_5
    (agree22 ⟨"vslice_backward","candidate_vslice_backward",8⟩ (by decide +kernel))
    (agree22 ⟨"vslice_backward_1","candidate_vslice_backward_1",8⟩ (by decide +kernel))
  have agree23 : ReadsAgree active24 a23 b23 :=
    prepend written23 active23 (by decide +kernel) (by decide +kernel) a22 b22 a23 b23
      agree22 result23.sameResult result23.originalFrame result23.candidateFrame
  have frameA23 : FrameOriginal writes24 baseA a23 :=
    prepend_frame_original written23 writes23 baseA a22 a23 frameA22 result23.originalFrame
  have frameB23 : FrameCandidate writes24 baseB b23 :=
    prepend_frame_candidate written23 writes23 baseB b22 b23 frameB22 result23.candidateFrame
  obtain ⟨a24,b24,result24⟩ := pairedStage24 rest bounds a23 b23
    caps.vadd_5 caps.candidate_vadd_5 caps.out
    (agree23 ⟨"vadd_5","candidate_vadd_5",8⟩ (by decide +kernel))
  have agree24 : ReadsAgree active25 a24 b24 :=
    prepend written24 active24 (by decide +kernel) (by decide +kernel) a23 b23 a24 b24
      agree23 result24.sameResult result24.originalFrame result24.candidateFrame
  have frameA24 : FrameOriginal writes25 baseA a24 :=
    prepend_frame_original written24 writes24 baseA a23 a24 frameA23 result24.originalFrame
  have frameB24 : FrameCandidate writes25 baseB b24 :=
    prepend_frame_candidate written24 writes24 baseB b23 b24 frameB23 result24.candidateFrame
  exact ⟨a24,b24,result21.originalTrace.concat (result22.originalTrace.concat (result23.originalTrace.concat (result24.originalTrace))),
    result21.candidateTrace.concat (result22.candidateTrace.concat (result23.candidateTrace.concat (result24.candidateTrace))),agree24,frameA24,frameB24⟩

#axiomsClean executeBlock21

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase
