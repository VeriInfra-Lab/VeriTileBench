import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block112
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage119
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage120
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage121
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage122
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage123
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage124
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage125

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active120 := written119 :: active119
def writes120 := written119 :: writes119
def active121 := written120 :: active120
def writes121 := written120 :: writes120
def active122 := written121 :: active121
def writes122 := written121 :: writes121
def active123 := written122 :: active122
def writes123 := written122 :: writes122
def active124 := written123 :: active123
def writes124 := written123 :: writes123
def active125 := written124 :: active124
def writes125 := written124 :: writes124
def active126 := written125 :: active125
def writes126 := written125 :: writes125

theorem executeBlock119 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active119 s t)
    (outsideA : FrameOriginal writes119 baseA s) (outsideB : FrameCandidate writes119 baseB t) :
    ∃ a b, Trace (model rest) bounds (original119.surfaceBody ++ original120.surfaceBody ++ original121.surfaceBody ++ original122.surfaceBody ++ original123.surfaceBody ++ original124.surfaceBody ++ original125.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate119.surfaceBody ++ candidate120.surfaceBody ++ candidate121.surfaceBody ++ candidate122.surfaceBody ++ candidate123.surfaceBody ++ candidate124.surfaceBody ++ candidate125.surfaceBody) t b ∧
      ReadsAgree active126 a b ∧ FrameOriginal writes126 baseA a ∧ FrameCandidate writes126 baseB b := by
  obtain ⟨a119,b119,result119⟩ := pairedStage119 rest bounds s t
    caps.vmul_28 caps.vmul_29 caps.candidate_vmul_28 caps.candidate_vmul_29 caps.vadd_14 caps.candidate_vadd_14
    (related ⟨"vmul_28","candidate_vmul_28",65536⟩ (by decide +kernel))
    (related ⟨"vmul_29","candidate_vmul_29",65536⟩ (by decide +kernel))
  have agree119 : ReadsAgree active120 a119 b119 :=
    prepend written119 active119 (by decide +kernel) (by decide +kernel) s t a119 b119
      related result119.sameResult result119.originalFrame result119.candidateFrame
  have frameA119 : FrameOriginal writes120 baseA a119 :=
    prepend_frame_original written119 writes119 baseA s a119 outsideA result119.originalFrame
  have frameB119 : FrameCandidate writes120 baseB b119 :=
    prepend_frame_candidate written119 writes119 baseB t b119 outsideB result119.candidateFrame
  obtain ⟨a120,b120,result120⟩ := pairedStage120 rest bounds a119 b119
    caps.vadd_10 caps.candidate_vadd_10 caps.vmul_30 caps.candidate_vmul_30
    (agree119 ⟨"vadd_10","candidate_vadd_10",393216⟩ (by decide +kernel))
  have agree120 : ReadsAgree active121 a120 b120 :=
    prepend written120 active120 (by decide +kernel) (by decide +kernel) a119 b119 a120 b120
      agree119 result120.sameResult result120.originalFrame result120.candidateFrame
  have frameA120 : FrameOriginal writes121 baseA a120 :=
    prepend_frame_original written120 writes120 baseA a119 a120 frameA119 result120.originalFrame
  have frameB120 : FrameCandidate writes121 baseB b120 :=
    prepend_frame_candidate written120 writes120 baseB b119 b120 frameB119 result120.candidateFrame
  obtain ⟨a121,b121,result121⟩ := pairedStage121 rest bounds a120 b120
    caps.vmul_27 caps.vmul_30 caps.candidate_vmul_27 caps.candidate_vmul_30 caps.vadd_15 caps.candidate_vadd_15
    (agree120 ⟨"vmul_27","candidate_vmul_27",65536⟩ (by decide +kernel))
    (agree120 ⟨"vmul_30","candidate_vmul_30",65536⟩ (by decide +kernel))
  have agree121 : ReadsAgree active122 a121 b121 :=
    prepend written121 active121 (by decide +kernel) (by decide +kernel) a120 b120 a121 b121
      agree120 result121.sameResult result121.originalFrame result121.candidateFrame
  have frameA121 : FrameOriginal writes122 baseA a121 :=
    prepend_frame_original written121 writes121 baseA a120 a121 frameA120 result121.originalFrame
  have frameB121 : FrameCandidate writes122 baseB b121 :=
    prepend_frame_candidate written121 writes121 baseB b120 b121 frameB120 result121.candidateFrame
  obtain ⟨a122,b122,result122⟩ := pairedStage122 rest bounds a121 b121
    caps.vadd_12 caps.candidate_vadd_12 caps.vslice_backward_6 caps.candidate_vslice_backward_6
    (agree121 ⟨"vadd_12","candidate_vadd_12",8192⟩ (by decide +kernel))
  have agree122 : ReadsAgree active123 a122 b122 :=
    prepend written122 active122 (by decide +kernel) (by decide +kernel) a121 b121 a122 b122
      agree121 result122.sameResult result122.originalFrame result122.candidateFrame
  have frameA122 : FrameOriginal writes123 baseA a122 :=
    prepend_frame_original written122 writes122 baseA a121 a122 frameA121 result122.originalFrame
  have frameB122 : FrameCandidate writes123 baseB b122 :=
    prepend_frame_candidate written122 writes122 baseB b121 b122 frameB121 result122.candidateFrame
  obtain ⟨a123,b123,result123⟩ := pairedStage123 rest bounds a122 b122
    caps.vadd_13 caps.candidate_vadd_13 caps.vslice_backward_7 caps.candidate_vslice_backward_7
    (agree122 ⟨"vadd_13","candidate_vadd_13",8192⟩ (by decide +kernel))
  have agree123 : ReadsAgree active124 a123 b123 :=
    prepend written123 active123 (by decide +kernel) (by decide +kernel) a122 b122 a123 b123
      agree122 result123.sameResult result123.originalFrame result123.candidateFrame
  have frameA123 : FrameOriginal writes124 baseA a123 :=
    prepend_frame_original written123 writes123 baseA a122 a123 frameA122 result123.originalFrame
  have frameB123 : FrameCandidate writes124 baseB b123 :=
    prepend_frame_candidate written123 writes123 baseB b122 b123 frameB122 result123.candidateFrame
  obtain ⟨a124,b124,result124⟩ := pairedStage124 rest bounds a123 b123
    caps.vslice_backward_6 caps.vslice_backward_7 caps.candidate_vslice_backward_6 caps.candidate_vslice_backward_7 caps.vadd_16 caps.candidate_vadd_16
    (agree123 ⟨"vslice_backward_6","candidate_vslice_backward_6",16384⟩ (by decide +kernel))
    (agree123 ⟨"vslice_backward_7","candidate_vslice_backward_7",16384⟩ (by decide +kernel))
  have agree124 : ReadsAgree active125 a124 b124 :=
    prepend written124 active124 (by decide +kernel) (by decide +kernel) a123 b123 a124 b124
      agree123 result124.sameResult result124.originalFrame result124.candidateFrame
  have frameA124 : FrameOriginal writes125 baseA a124 :=
    prepend_frame_original written124 writes124 baseA a123 a124 frameA123 result124.originalFrame
  have frameB124 : FrameCandidate writes125 baseB b124 :=
    prepend_frame_candidate written124 writes124 baseB b123 b124 frameB123 result124.candidateFrame
  obtain ⟨a125,b125,result125⟩ := pairedStage125 rest bounds a124 b124
    caps.vadd_14 caps.candidate_vadd_14 caps.vslice_backward_8 caps.candidate_vslice_backward_8
    (agree124 ⟨"vadd_14","candidate_vadd_14",65536⟩ (by decide +kernel))
  have agree125 : ReadsAgree active126 a125 b125 :=
    prepend written125 active125 (by decide +kernel) (by decide +kernel) a124 b124 a125 b125
      agree124 result125.sameResult result125.originalFrame result125.candidateFrame
  have frameA125 : FrameOriginal writes126 baseA a125 :=
    prepend_frame_original written125 writes125 baseA a124 a125 frameA124 result125.originalFrame
  have frameB125 : FrameCandidate writes126 baseB b125 :=
    prepend_frame_candidate written125 writes125 baseB b124 b125 frameB124 result125.candidateFrame
  exact ⟨a125,b125,result119.originalTrace.concat (result120.originalTrace.concat (result121.originalTrace.concat (result122.originalTrace.concat (result123.originalTrace.concat (result124.originalTrace.concat (result125.originalTrace)))))),
    result119.candidateTrace.concat (result120.candidateTrace.concat (result121.candidateTrace.concat (result122.candidateTrace.concat (result123.candidateTrace.concat (result124.candidateTrace.concat (result125.candidateTrace)))))),agree125,frameA125,frameB125⟩

#axiomsClean executeBlock119

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
