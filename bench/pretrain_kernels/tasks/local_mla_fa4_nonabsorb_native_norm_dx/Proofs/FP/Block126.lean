import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block119
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage126
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage127
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage128
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage129
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage130
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage131
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage132

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active127 := written126 :: active126
def writes127 := written126 :: writes126
def active128 := written127 :: active127
def writes128 := written127 :: writes127
def active129 := written128 :: active128
def writes129 := written128 :: writes128
def active130 := written129 :: active129
def writes130 := written129 :: writes129
def active131 := written130 :: active130
def writes131 := written130 :: writes130
def active132 := written131 :: active131
def writes132 := written131 :: writes131
def active133 := written132 :: active132
def writes133 := written132 :: writes132

theorem executeBlock126 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active126 s t)
    (outsideA : FrameOriginal writes126 baseA s) (outsideB : FrameCandidate writes126 baseB t) :
    ∃ a b, Trace (model rest) bounds (original126.surfaceBody ++ original127.surfaceBody ++ original128.surfaceBody ++ original129.surfaceBody ++ original130.surfaceBody ++ original131.surfaceBody ++ original132.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate126.surfaceBody ++ candidate127.surfaceBody ++ candidate128.surfaceBody ++ candidate129.surfaceBody ++ candidate130.surfaceBody ++ candidate131.surfaceBody ++ candidate132.surfaceBody) t b ∧
      ReadsAgree active133 a b ∧ FrameOriginal writes133 baseA a ∧ FrameCandidate writes133 baseB b := by
  obtain ⟨a126,b126,result126⟩ := pairedStage126 rest bounds s t
    caps.vadd_15 caps.candidate_vadd_15 caps.vslice_backward_9 caps.candidate_vslice_backward_9
    (related ⟨"vadd_15","candidate_vadd_15",65536⟩ (by decide +kernel))
  have agree126 : ReadsAgree active127 a126 b126 :=
    prepend written126 active126 (by decide +kernel) (by decide +kernel) s t a126 b126
      related result126.sameResult result126.originalFrame result126.candidateFrame
  have frameA126 : FrameOriginal writes127 baseA a126 :=
    prepend_frame_original written126 writes126 baseA s a126 outsideA result126.originalFrame
  have frameB126 : FrameCandidate writes127 baseB b126 :=
    prepend_frame_candidate written126 writes126 baseB t b126 outsideB result126.candidateFrame
  obtain ⟨a127,b127,result127⟩ := pairedStage127 rest bounds a126 b126
    caps.vslice_backward_8 caps.vslice_backward_9 caps.candidate_vslice_backward_8 caps.candidate_vslice_backward_9 caps.vadd_17 caps.candidate_vadd_17
    (agree126 ⟨"vslice_backward_8","candidate_vslice_backward_8",131072⟩ (by decide +kernel))
    (agree126 ⟨"vslice_backward_9","candidate_vslice_backward_9",131072⟩ (by decide +kernel))
  have agree127 : ReadsAgree active128 a127 b127 :=
    prepend written127 active127 (by decide +kernel) (by decide +kernel) a126 b126 a127 b127
      agree126 result127.sameResult result127.originalFrame result127.candidateFrame
  have frameA127 : FrameOriginal writes128 baseA a127 :=
    prepend_frame_original written127 writes127 baseA a126 a127 frameA126 result127.originalFrame
  have frameB127 : FrameCandidate writes128 baseB b127 :=
    prepend_frame_candidate written127 writes127 baseB b126 b127 frameB126 result127.candidateFrame
  obtain ⟨a128,b128,result128⟩ := pairedStage128 rest bounds a127 b127
    caps.vadd_10 caps.vadd_17 caps.candidate_vadd_10 caps.candidate_vadd_17 caps.vcat_5 caps.candidate_vcat_5
    (agree127 ⟨"vadd_10","candidate_vadd_10",393216⟩ (by decide +kernel))
    (agree127 ⟨"vadd_17","candidate_vadd_17",131072⟩ (by decide +kernel))
  have agree128 : ReadsAgree active129 a128 b128 :=
    prepend written128 active128 (by decide +kernel) (by decide +kernel) a127 b127 a128 b128
      agree127 result128.sameResult result128.originalFrame result128.candidateFrame
  have frameA128 : FrameOriginal writes129 baseA a128 :=
    prepend_frame_original written128 writes128 baseA a127 a128 frameA127 result128.originalFrame
  have frameB128 : FrameCandidate writes129 baseB b128 :=
    prepend_frame_candidate written128 writes128 baseB b127 b128 frameB127 result128.candidateFrame
  obtain ⟨a129,b129,result129⟩ := pairedStage129 rest bounds a128 b128
    caps.vselect_backward caps.candidate_vselect_backward caps.vto_copy_32 caps.candidate_vto_copy_32
    (agree128 ⟨"vselect_backward","candidate_vselect_backward",65536⟩ (by decide +kernel))
  have agree129 : ReadsAgree active130 a129 b129 :=
    prepend written129 active129 (by decide +kernel) (by decide +kernel) a128 b128 a129 b129
      agree128 result129.sameResult result129.originalFrame result129.candidateFrame
  have frameA129 : FrameOriginal writes130 baseA a129 :=
    prepend_frame_original written129 writes129 baseA a128 a129 frameA128 result129.originalFrame
  have frameB129 : FrameCandidate writes130 baseB b129 :=
    prepend_frame_candidate written129 writes129 baseB b128 b129 frameB128 result129.candidateFrame
  obtain ⟨a130,b130,result130⟩ := pairedStage130 rest bounds a129 b129
    caps.vto_copy_32 caps.vto_copy_4 caps.candidate_vto_copy_32 caps.candidate_vto_copy_4 caps.vmul_31 caps.candidate_vmul_31
    (agree129 ⟨"vto_copy_32","candidate_vto_copy_32",65536⟩ (by decide +kernel))
    (agree129 ⟨"vto_copy_4","candidate_vto_copy_4",256⟩ (by decide +kernel))
  have agree130 : ReadsAgree active131 a130 b130 :=
    prepend written130 active130 (by decide +kernel) (by decide +kernel) a129 b129 a130 b130
      agree129 result130.sameResult result130.originalFrame result130.candidateFrame
  have frameA130 : FrameOriginal writes131 baseA a130 :=
    prepend_frame_original written130 writes130 baseA a129 a130 frameA129 result130.originalFrame
  have frameB130 : FrameCandidate writes131 baseB b130 :=
    prepend_frame_candidate written130 writes130 baseB b129 b130 frameB129 result130.candidateFrame
  obtain ⟨a131,b131,result131⟩ := pairedStage131 rest bounds a130 b130
    caps.vmul_31 caps.vto_copy_18 caps.candidate_vmul_31 caps.candidate_vto_copy_18 caps.vmul_32 caps.candidate_vmul_32
    (agree130 ⟨"vmul_31","candidate_vmul_31",65536⟩ (by decide +kernel))
    (agree130 ⟨"vto_copy_18","candidate_vto_copy_18",65536⟩ (by decide +kernel))
  have agree131 : ReadsAgree active132 a131 b131 :=
    prepend written131 active131 (by decide +kernel) (by decide +kernel) a130 b130 a131 b131
      agree130 result131.sameResult result131.originalFrame result131.candidateFrame
  have frameA131 : FrameOriginal writes132 baseA a131 :=
    prepend_frame_original written131 writes131 baseA a130 a131 frameA130 result131.originalFrame
  have frameB131 : FrameCandidate writes132 baseB b131 :=
    prepend_frame_candidate written131 writes131 baseB b130 b131 frameB130 result131.candidateFrame
  obtain ⟨a132,b132,result132⟩ := pairedStage132 rest bounds a131 b131
    caps.vmul_31 caps.vrsqrt_1 caps.candidate_vmul_31 caps.candidate_vrsqrt_1 caps.vmul_33 caps.candidate_vmul_33
    (agree131 ⟨"vmul_31","candidate_vmul_31",65536⟩ (by decide +kernel))
    (agree131 ⟨"vrsqrt_1","candidate_vrsqrt_1",256⟩ (by decide +kernel))
  have agree132 : ReadsAgree active133 a132 b132 :=
    prepend written132 active132 (by decide +kernel) (by decide +kernel) a131 b131 a132 b132
      agree131 result132.sameResult result132.originalFrame result132.candidateFrame
  have frameA132 : FrameOriginal writes133 baseA a132 :=
    prepend_frame_original written132 writes132 baseA a131 a132 frameA131 result132.originalFrame
  have frameB132 : FrameCandidate writes133 baseB b132 :=
    prepend_frame_candidate written132 writes132 baseB b131 b132 frameB131 result132.candidateFrame
  exact ⟨a132,b132,result126.originalTrace.concat (result127.originalTrace.concat (result128.originalTrace.concat (result129.originalTrace.concat (result130.originalTrace.concat (result131.originalTrace.concat (result132.originalTrace)))))),
    result126.candidateTrace.concat (result127.candidateTrace.concat (result128.candidateTrace.concat (result129.candidateTrace.concat (result130.candidateTrace.concat (result131.candidateTrace.concat (result132.candidateTrace)))))),agree132,frameA132,frameB132⟩

#axiomsClean executeBlock126

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
