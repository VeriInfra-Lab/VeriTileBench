import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block126
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage133
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage134
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage135
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage136
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage137
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage138
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage139

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active134 := written133 :: active133
def writes134 := written133 :: writes133
def active135 := written134 :: active134
def writes135 := written134 :: writes134
def active136 := written135 :: active135
def writes136 := written135 :: writes135
def active137 := written136 :: active136
def writes137 := written136 :: writes136
def active138 := written137 :: active137
def writes138 := written137 :: writes137
def active139 := written138 :: active138
def writes139 := written138 :: writes138
def active140 := written139 :: active139
def writes140 := written139 :: writes139

theorem executeBlock133 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active133 s t)
    (outsideA : FrameOriginal writes133 baseA s) (outsideB : FrameCandidate writes133 baseB t) :
    ∃ a b, Trace (model rest) bounds (original133.surfaceBody ++ original134.surfaceBody ++ original135.surfaceBody ++ original136.surfaceBody ++ original137.surfaceBody ++ original138.surfaceBody ++ original139.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate133.surfaceBody ++ candidate134.surfaceBody ++ candidate135.surfaceBody ++ candidate136.surfaceBody ++ candidate137.surfaceBody ++ candidate138.surfaceBody ++ candidate139.surfaceBody) t b ∧
      ReadsAgree active140 a b ∧ FrameOriginal writes140 baseA a ∧ FrameCandidate writes140 baseB b := by
  obtain ⟨a133,b133,result133⟩ := pairedStage133 rest bounds s t
    caps.vmul_32 caps.candidate_vmul_32 caps.vsum_2 caps.candidate_vsum_2
    (related ⟨"vmul_32","candidate_vmul_32",65536⟩ (by decide +kernel))
  have agree133 : ReadsAgree active134 a133 b133 :=
    prepend written133 active133 (by decide +kernel) (by decide +kernel) s t a133 b133
      related result133.sameResult result133.originalFrame result133.candidateFrame
  have frameA133 : FrameOriginal writes134 baseA a133 :=
    prepend_frame_original written133 writes133 baseA s a133 outsideA result133.originalFrame
  have frameB133 : FrameCandidate writes134 baseB b133 :=
    prepend_frame_candidate written133 writes133 baseB t b133 outsideB result133.candidateFrame
  obtain ⟨a134,b134,result134⟩ := pairedStage134 rest bounds a133 b133
    caps.vrsqrt_1 caps.candidate_vrsqrt_1 caps.vpow_3 caps.candidate_vpow_3
    (agree133 ⟨"vrsqrt_1","candidate_vrsqrt_1",256⟩ (by decide +kernel))
  have agree134 : ReadsAgree active135 a134 b134 :=
    prepend written134 active134 (by decide +kernel) (by decide +kernel) a133 b133 a134 b134
      agree133 result134.sameResult result134.originalFrame result134.candidateFrame
  have frameA134 : FrameOriginal writes135 baseA a134 :=
    prepend_frame_original written134 writes134 baseA a133 a134 frameA133 result134.originalFrame
  have frameB134 : FrameCandidate writes135 baseB b134 :=
    prepend_frame_candidate written134 writes134 baseB b133 b134 frameB133 result134.candidateFrame
  obtain ⟨a135,b135,result135⟩ := pairedStage135 rest bounds a134 b134
    caps.vsum_2 caps.candidate_vsum_2 caps.vmul_34 caps.candidate_vmul_34
    (agree134 ⟨"vsum_2","candidate_vsum_2",256⟩ (by decide +kernel))
  have agree135 : ReadsAgree active136 a135 b135 :=
    prepend written135 active135 (by decide +kernel) (by decide +kernel) a134 b134 a135 b135
      agree134 result135.sameResult result135.originalFrame result135.candidateFrame
  have frameA135 : FrameOriginal writes136 baseA a135 :=
    prepend_frame_original written135 writes135 baseA a134 a135 frameA134 result135.originalFrame
  have frameB135 : FrameCandidate writes136 baseB b135 :=
    prepend_frame_candidate written135 writes135 baseB b134 b135 frameB134 result135.candidateFrame
  obtain ⟨a136,b136,result136⟩ := pairedStage136 rest bounds a135 b135
    caps.vmul_34 caps.vpow_3 caps.candidate_vmul_34 caps.candidate_vpow_3 caps.vmul_35 caps.candidate_vmul_35
    (agree135 ⟨"vmul_34","candidate_vmul_34",256⟩ (by decide +kernel))
    (agree135 ⟨"vpow_3","candidate_vpow_3",256⟩ (by decide +kernel))
  have agree136 : ReadsAgree active137 a136 b136 :=
    prepend written136 active136 (by decide +kernel) (by decide +kernel) a135 b135 a136 b136
      agree135 result136.sameResult result136.originalFrame result136.candidateFrame
  have frameA136 : FrameOriginal writes137 baseA a136 :=
    prepend_frame_original written136 writes136 baseA a135 a136 frameA135 result136.originalFrame
  have frameB136 : FrameCandidate writes137 baseB b136 :=
    prepend_frame_candidate written136 writes136 baseB b135 b136 frameB135 result136.candidateFrame
  obtain ⟨a137,b137,result137⟩ := pairedStage137 rest bounds a136 b136
    caps.vmul_35 caps.candidate_vmul_35 caps.vdiv caps.candidate_vdiv
    (agree136 ⟨"vmul_35","candidate_vmul_35",256⟩ (by decide +kernel))
  have agree137 : ReadsAgree active138 a137 b137 :=
    prepend written137 active137 (by decide +kernel) (by decide +kernel) a136 b136 a137 b137
      agree136 result137.sameResult result137.originalFrame result137.candidateFrame
  have frameA137 : FrameOriginal writes138 baseA a137 :=
    prepend_frame_original written137 writes137 baseA a136 a137 frameA136 result137.originalFrame
  have frameB137 : FrameCandidate writes138 baseB b137 :=
    prepend_frame_candidate written137 writes137 baseB b136 b137 frameB136 result137.candidateFrame
  obtain ⟨a138,b138,result138⟩ := pairedStage138 rest bounds a137 b137
    caps.vto_copy_18 caps.candidate_vto_copy_18 caps.vpow_4 caps.candidate_vpow_4
    (agree137 ⟨"vto_copy_18","candidate_vto_copy_18",65536⟩ (by decide +kernel))
  have agree138 : ReadsAgree active139 a138 b138 :=
    prepend written138 active138 (by decide +kernel) (by decide +kernel) a137 b137 a138 b138
      agree137 result138.sameResult result138.originalFrame result138.candidateFrame
  have frameA138 : FrameOriginal writes139 baseA a138 :=
    prepend_frame_original written138 writes138 baseA a137 a138 frameA137 result138.originalFrame
  have frameB138 : FrameCandidate writes139 baseB b138 :=
    prepend_frame_candidate written138 writes138 baseB b137 b138 frameB137 result138.candidateFrame
  obtain ⟨a139,b139,result139⟩ := pairedStage139 rest bounds a138 b138
    caps.vpow_4 caps.candidate_vpow_4 caps.vmul_36 caps.candidate_vmul_36
    (agree138 ⟨"vpow_4","candidate_vpow_4",65536⟩ (by decide +kernel))
  have agree139 : ReadsAgree active140 a139 b139 :=
    prepend written139 active139 (by decide +kernel) (by decide +kernel) a138 b138 a139 b139
      agree138 result139.sameResult result139.originalFrame result139.candidateFrame
  have frameA139 : FrameOriginal writes140 baseA a139 :=
    prepend_frame_original written139 writes139 baseA a138 a139 frameA138 result139.originalFrame
  have frameB139 : FrameCandidate writes140 baseB b139 :=
    prepend_frame_candidate written139 writes139 baseB b138 b139 frameB138 result139.candidateFrame
  exact ⟨a139,b139,result133.originalTrace.concat (result134.originalTrace.concat (result135.originalTrace.concat (result136.originalTrace.concat (result137.originalTrace.concat (result138.originalTrace.concat (result139.originalTrace)))))),
    result133.candidateTrace.concat (result134.candidateTrace.concat (result135.candidateTrace.concat (result136.candidateTrace.concat (result137.candidateTrace.concat (result138.candidateTrace.concat (result139.candidateTrace)))))),agree139,frameA139,frameB139⟩

#axiomsClean executeBlock133

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
