import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Block007
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage014
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage015
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage016
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage017
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage018
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage019
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage020

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active15 := written14 :: active14
def writes15 := written14 :: writes14
def active16 := written15 :: active15
def writes16 := written15 :: writes15
def active17 := written16 :: active16
def writes17 := written16 :: writes16
def active18 := written17 :: active17
def writes18 := written17 :: writes17
def active19 := written18 :: active18
def writes19 := written18 :: writes18
def active20 := written19 :: active19
def writes20 := written19 :: writes19
def active21 := written20 :: active20
def writes21 := written20 :: writes20

theorem executeBlock14 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active14 s t)
    (outsideA : FrameOriginal writes14 baseA s) (outsideB : FrameCandidate writes14 baseB t) :
    ∃ a b, Trace (model rest) bounds (original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ original17.surfaceBody ++ original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody) t b ∧
      ReadsAgree active21 a b ∧ FrameOriginal writes21 baseA a ∧ FrameCandidate writes21 baseB b := by
  obtain ⟨a14,b14,result14⟩ := pairedStage14 rest bounds s t
    caps.vmul_4 caps.candidate_vmul_4 caps.vsum_2 caps.candidate_vsum_2
    (related ⟨"vmul_4","candidate_vmul_4",134217728⟩ (by decide +kernel))
  have agree14 : ReadsAgree active15 a14 b14 :=
    prepend written14 active14 (by decide +kernel) (by decide +kernel) s t a14 b14
      related result14.sameResult result14.originalFrame result14.candidateFrame
  have frameA14 : FrameOriginal writes15 baseA a14 :=
    prepend_frame_original written14 writes14 baseA s a14 outsideA result14.originalFrame
  have frameB14 : FrameCandidate writes15 baseB b14 :=
    prepend_frame_candidate written14 writes14 baseB t b14 outsideB result14.candidateFrame
  obtain ⟨a15,b15,result15⟩ := pairedStage15 rest bounds a14 b14
    caps.vsum_2 caps.vsigmoid caps.candidate_vsum_2 caps.candidate_vsigmoid caps.vsigmoid_backward caps.candidate_vsigmoid_backward
    (agree14 ⟨"vsum_2","candidate_vsum_2",65536⟩ (by decide +kernel))
    (agree14 ⟨"vsigmoid","candidate_vsigmoid",65536⟩ (by decide +kernel))
  have agree15 : ReadsAgree active16 a15 b15 :=
    prepend written15 active15 (by decide +kernel) (by decide +kernel) a14 b14 a15 b15
      agree14 result15.sameResult result15.originalFrame result15.candidateFrame
  have frameA15 : FrameOriginal writes16 baseA a15 :=
    prepend_frame_original written15 writes15 baseA a14 a15 frameA14 result15.originalFrame
  have frameB15 : FrameCandidate writes16 baseB b15 :=
    prepend_frame_candidate written15 writes15 baseB b14 b15 frameB14 result15.candidateFrame
  obtain ⟨a16,b16,result16⟩ := pairedStage16 rest bounds a15 b15
    caps.vsigmoid_backward caps.input2 caps.candidate_vsigmoid_backward caps.vmul_5 caps.candidate_vmul_5
    (agree15 ⟨"vsigmoid_backward","candidate_vsigmoid_backward",65536⟩ (by decide +kernel))
    (agree15 ⟨"input2","input2",1⟩ (by decide +kernel))
  have agree16 : ReadsAgree active17 a16 b16 :=
    prepend written16 active16 (by decide +kernel) (by decide +kernel) a15 b15 a16 b16
      agree15 result16.sameResult result16.originalFrame result16.candidateFrame
  have frameA16 : FrameOriginal writes17 baseA a16 :=
    prepend_frame_original written16 writes16 baseA a15 a16 frameA15 result16.originalFrame
  have frameB16 : FrameCandidate writes17 baseB b16 :=
    prepend_frame_candidate written16 writes16 baseB b15 b16 frameB15 result16.candidateFrame
  obtain ⟨a17,b17,result17⟩ := pairedStage17 rest bounds a16 b16
    caps.vmul_5 caps.vmm caps.candidate_vmul_5 caps.candidate_vmm caps.vmul_6 caps.candidate_vmul_6
    (agree16 ⟨"vmul_5","candidate_vmul_5",65536⟩ (by decide +kernel))
    (agree16 ⟨"vmm","candidate_vmm",65536⟩ (by decide +kernel))
  have agree17 : ReadsAgree active18 a17 b17 :=
    prepend written17 active17 (by decide +kernel) (by decide +kernel) a16 b16 a17 b17
      agree16 result17.sameResult result17.originalFrame result17.candidateFrame
  have frameA17 : FrameOriginal writes18 baseA a17 :=
    prepend_frame_original written17 writes17 baseA a16 a17 frameA16 result17.originalFrame
  have frameB17 : FrameCandidate writes18 baseB b17 :=
    prepend_frame_candidate written17 writes17 baseB b16 b17 frameB16 result17.candidateFrame
  obtain ⟨a18,b18,result18⟩ := pairedStage18 rest bounds a17 b17
    caps.vmul_5 caps.vrsqrt caps.candidate_vmul_5 caps.candidate_vrsqrt caps.vmul_7 caps.candidate_vmul_7
    (agree17 ⟨"vmul_5","candidate_vmul_5",65536⟩ (by decide +kernel))
    (agree17 ⟨"vrsqrt","candidate_vrsqrt",8192⟩ (by decide +kernel))
  have agree18 : ReadsAgree active19 a18 b18 :=
    prepend written18 active18 (by decide +kernel) (by decide +kernel) a17 b17 a18 b18
      agree17 result18.sameResult result18.originalFrame result18.candidateFrame
  have frameA18 : FrameOriginal writes19 baseA a18 :=
    prepend_frame_original written18 writes18 baseA a17 a18 frameA17 result18.originalFrame
  have frameB18 : FrameCandidate writes19 baseB b18 :=
    prepend_frame_candidate written18 writes18 baseB b17 b18 frameB17 result18.candidateFrame
  obtain ⟨a19,b19,result19⟩ := pairedStage19 rest bounds a18 b18
    caps.vmul_6 caps.candidate_vmul_6 caps.vsum_3 caps.candidate_vsum_3
    (agree18 ⟨"vmul_6","candidate_vmul_6",65536⟩ (by decide +kernel))
  have agree19 : ReadsAgree active20 a19 b19 :=
    prepend written19 active19 (by decide +kernel) (by decide +kernel) a18 b18 a19 b19
      agree18 result19.sameResult result19.originalFrame result19.candidateFrame
  have frameA19 : FrameOriginal writes20 baseA a19 :=
    prepend_frame_original written19 writes19 baseA a18 a19 frameA18 result19.originalFrame
  have frameB19 : FrameCandidate writes20 baseB b19 :=
    prepend_frame_candidate written19 writes19 baseB b18 b19 frameB18 result19.candidateFrame
  obtain ⟨a20,b20,result20⟩ := pairedStage20 rest bounds a19 b19
    caps.vmul_7 caps.input1 caps.candidate_vmul_7 caps.vmm_1 caps.candidate_vmm_1
    (agree19 ⟨"vmul_7","candidate_vmul_7",65536⟩ (by decide +kernel))
    (agree19 ⟨"input1","input1",131072⟩ (by decide +kernel))
  have agree20 : ReadsAgree active21 a20 b20 :=
    prepend written20 active20 (by decide +kernel) (by decide +kernel) a19 b19 a20 b20
      agree19 result20.sameResult result20.originalFrame result20.candidateFrame
  have frameA20 : FrameOriginal writes21 baseA a20 :=
    prepend_frame_original written20 writes20 baseA a19 a20 frameA19 result20.originalFrame
  have frameB20 : FrameCandidate writes21 baseB b20 :=
    prepend_frame_candidate written20 writes20 baseB b19 b20 frameB19 result20.candidateFrame
  exact ⟨a20,b20,result14.originalTrace.concat (result15.originalTrace.concat (result16.originalTrace.concat (result17.originalTrace.concat (result18.originalTrace.concat (result19.originalTrace.concat (result20.originalTrace)))))),
    result14.candidateTrace.concat (result15.candidateTrace.concat (result16.candidateTrace.concat (result17.candidateTrace.concat (result18.candidateTrace.concat (result19.candidateTrace.concat (result20.candidateTrace)))))),agree20,frameA20,frameB20⟩

#axiomsClean executeBlock14

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
