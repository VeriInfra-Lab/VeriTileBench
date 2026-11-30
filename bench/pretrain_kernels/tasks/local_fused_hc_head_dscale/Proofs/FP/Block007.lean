import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Block000
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage007
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage008
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage009
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage010
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage011
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage012
import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Stage013

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active8 := written7 :: active7
def writes8 := written7 :: writes7
def active9 := written8 :: active8
def writes9 := written8 :: writes8
def active10 := written9 :: active9
def writes10 := written9 :: writes9
def active11 := written10 :: active10
def writes11 := written10 :: writes10
def active12 := written11 :: active11
def writes12 := written11 :: writes11
def active13 := written12 :: active12
def writes13 := written12 :: writes12
def active14 := written13 :: active13
def writes14 := written13 :: writes13

theorem executeBlock7 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active7 s t)
    (outsideA : FrameOriginal writes7 baseA s) (outsideB : FrameCandidate writes7 baseB t) :
    ∃ a b, Trace (model rest) bounds (original7.surfaceBody ++ original8.surfaceBody ++ original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++ original12.surfaceBody ++ original13.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody ++ candidate12.surfaceBody ++ candidate13.surfaceBody) t b ∧
      ReadsAgree active14 a b ∧ FrameOriginal writes14 baseA a ∧ FrameCandidate writes14 baseB b := by
  obtain ⟨a7,b7,result7⟩ := pairedStage7 rest bounds s t
    caps.vmul caps.input2 caps.candidate_vmul caps.vmul_1 caps.candidate_vmul_1
    (related ⟨"vmul","candidate_vmul",32768⟩ (by decide +kernel))
    (related ⟨"input2","input2",1⟩ (by decide +kernel))
  have agree7 : ReadsAgree active8 a7 b7 :=
    prepend written7 active7 (by decide +kernel) (by decide +kernel) s t a7 b7
      related result7.sameResult result7.originalFrame result7.candidateFrame
  have frameA7 : FrameOriginal writes8 baseA a7 :=
    prepend_frame_original written7 writes7 baseA s a7 outsideA result7.originalFrame
  have frameB7 : FrameCandidate writes8 baseB b7 :=
    prepend_frame_candidate written7 writes7 baseB t b7 outsideB result7.candidateFrame
  obtain ⟨a8,b8,result8⟩ := pairedStage8 rest bounds a7 b7
    caps.vmul_1 caps.input3 caps.candidate_vmul_1 caps.vadd_1 caps.candidate_vadd_1
    (agree7 ⟨"vmul_1","candidate_vmul_1",32768⟩ (by decide +kernel))
    (agree7 ⟨"input3","input3",4⟩ (by decide +kernel))
  have agree8 : ReadsAgree active9 a8 b8 :=
    prepend written8 active8 (by decide +kernel) (by decide +kernel) a7 b7 a8 b8
      agree7 result8.sameResult result8.originalFrame result8.candidateFrame
  have frameA8 : FrameOriginal writes9 baseA a8 :=
    prepend_frame_original written8 writes8 baseA a7 a8 frameA7 result8.originalFrame
  have frameB8 : FrameCandidate writes9 baseB b8 :=
    prepend_frame_candidate written8 writes8 baseB b7 b8 frameB7 result8.candidateFrame
  obtain ⟨a9,b9,result9⟩ := pairedStage9 rest bounds a8 b8
    caps.vadd_1 caps.candidate_vadd_1 caps.vsigmoid caps.candidate_vsigmoid
    (agree8 ⟨"vadd_1","candidate_vadd_1",32768⟩ (by decide +kernel))
  have agree9 : ReadsAgree active10 a9 b9 :=
    prepend written9 active9 (by decide +kernel) (by decide +kernel) a8 b8 a9 b9
      agree8 result9.sameResult result9.originalFrame result9.candidateFrame
  have frameA9 : FrameOriginal writes10 baseA a9 :=
    prepend_frame_original written9 writes9 baseA a8 a9 frameA8 result9.originalFrame
  have frameB9 : FrameCandidate writes10 baseB b9 :=
    prepend_frame_candidate written9 writes9 baseB b8 b9 frameB8 result9.candidateFrame
  obtain ⟨a10,b10,result10⟩ := pairedStage10 rest bounds a9 b9
    caps.input4 caps.vto_copy_2 caps.candidate_vto_copy_2
    (agree9 ⟨"input4","input4",16777216⟩ (by decide +kernel))
  have agree10 : ReadsAgree active11 a10 b10 :=
    prepend written10 active10 (by decide +kernel) (by decide +kernel) a9 b9 a10 b10
      agree9 result10.sameResult result10.originalFrame result10.candidateFrame
  have frameA10 : FrameOriginal writes11 baseA a10 :=
    prepend_frame_original written10 writes10 baseA a9 a10 frameA9 result10.originalFrame
  have frameB10 : FrameCandidate writes11 baseB b10 :=
    prepend_frame_candidate written10 writes10 baseB b9 b10 frameB9 result10.candidateFrame
  obtain ⟨a11,b11,result11⟩ := pairedStage11 rest bounds a10 b10
    caps.vto_copy_2 caps.vto_copy caps.candidate_vto_copy_2 caps.candidate_vto_copy caps.vmul_3 caps.candidate_vmul_3
    (agree10 ⟨"vto_copy_2","candidate_vto_copy_2",16777216⟩ (by decide +kernel))
    (agree10 ⟨"vto_copy","candidate_vto_copy",67108864⟩ (by decide +kernel))
  have agree11 : ReadsAgree active12 a11 b11 :=
    prepend written11 active11 (by decide +kernel) (by decide +kernel) a10 b10 a11 b11
      agree10 result11.sameResult result11.originalFrame result11.candidateFrame
  have frameA11 : FrameOriginal writes12 baseA a11 :=
    prepend_frame_original written11 writes11 baseA a10 a11 frameA10 result11.originalFrame
  have frameB11 : FrameCandidate writes12 baseB b11 :=
    prepend_frame_candidate written11 writes11 baseB b10 b11 frameB10 result11.candidateFrame
  obtain ⟨a12,b12,result12⟩ := pairedStage12 rest bounds a11 b11
    caps.vmul_3 caps.candidate_vmul_3 caps.vsum_2 caps.candidate_vsum_2
    (agree11 ⟨"vmul_3","candidate_vmul_3",67108864⟩ (by decide +kernel))
  have agree12 : ReadsAgree active13 a12 b12 :=
    prepend written12 active12 (by decide +kernel) (by decide +kernel) a11 b11 a12 b12
      agree11 result12.sameResult result12.originalFrame result12.candidateFrame
  have frameA12 : FrameOriginal writes13 baseA a12 :=
    prepend_frame_original written12 writes12 baseA a11 a12 frameA11 result12.originalFrame
  have frameB12 : FrameCandidate writes13 baseB b12 :=
    prepend_frame_candidate written12 writes12 baseB b11 b12 frameB11 result12.candidateFrame
  obtain ⟨a13,b13,result13⟩ := pairedStage13 rest bounds a12 b12
    caps.vsum_2 caps.vsigmoid caps.candidate_vsum_2 caps.candidate_vsigmoid caps.vsigmoid_backward caps.candidate_vsigmoid_backward
    (agree12 ⟨"vsum_2","candidate_vsum_2",32768⟩ (by decide +kernel))
    (agree12 ⟨"vsigmoid","candidate_vsigmoid",32768⟩ (by decide +kernel))
  have agree13 : ReadsAgree active14 a13 b13 :=
    prepend written13 active13 (by decide +kernel) (by decide +kernel) a12 b12 a13 b13
      agree12 result13.sameResult result13.originalFrame result13.candidateFrame
  have frameA13 : FrameOriginal writes14 baseA a13 :=
    prepend_frame_original written13 writes13 baseA a12 a13 frameA12 result13.originalFrame
  have frameB13 : FrameCandidate writes14 baseB b13 :=
    prepend_frame_candidate written13 writes13 baseB b12 b13 frameB12 result13.candidateFrame
  exact ⟨a13,b13,result7.originalTrace.concat (result8.originalTrace.concat (result9.originalTrace.concat (result10.originalTrace.concat (result11.originalTrace.concat (result12.originalTrace.concat (result13.originalTrace)))))),
    result7.candidateTrace.concat (result8.candidateTrace.concat (result9.candidateTrace.concat (result10.candidateTrace.concat (result11.candidateTrace.concat (result12.candidateTrace.concat (result13.candidateTrace)))))),agree13,frameA13,frameB13⟩

#axiomsClean executeBlock7

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
