import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block077
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage084
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage085
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage086
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage087
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage088
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage089
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage090

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active85 := written84 :: active84
def writes85 := written84 :: writes84
def active86 := written85 :: active85
def writes86 := written85 :: writes85
def active87 := written86 :: active86
def writes87 := written86 :: writes86
def active88 := written87 :: active87
def writes88 := written87 :: writes87
def active89 := written88 :: active88
def writes89 := written88 :: writes88
def active90 := written89 :: active89
def writes90 := written89 :: writes89
def active91 := written90 :: active90
def writes91 := written90 :: writes90

theorem executeBlock84 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active84 s t)
    (outsideA : FrameOriginal writes84 baseA s) (outsideB : FrameCandidate writes84 baseB t) :
    ∃ a b, Trace (model rest) bounds (original84.surfaceBody ++ original85.surfaceBody ++ original86.surfaceBody ++ original87.surfaceBody ++ original88.surfaceBody ++ original89.surfaceBody ++ original90.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate84.surfaceBody ++ candidate85.surfaceBody ++ candidate86.surfaceBody ++ candidate87.surfaceBody ++ candidate88.surfaceBody ++ candidate89.surfaceBody ++ candidate90.surfaceBody) t b ∧
      ReadsAgree active91 a b ∧ FrameOriginal writes91 baseA a ∧ FrameCandidate writes91 baseB b := by
  obtain ⟨a84,b84,result84⟩ := pairedStage84 rest bounds s t
    caps.vto_copy_23 caps.vmm_4 caps.candidate_vto_copy_23 caps.candidate_vmm_4 caps.vbmm_9 caps.candidate_vbmm_9
    (related ⟨"vto_copy_23","candidate_vto_copy_23",131072⟩ (by decide +kernel))
    (related ⟨"vmm_4","candidate_vmm_4",262144⟩ (by decide +kernel))
  have agree84 : ReadsAgree active85 a84 b84 :=
    prepend written84 active84 (by decide +kernel) (by decide +kernel) s t a84 b84
      related result84.sameResult result84.originalFrame result84.candidateFrame
  have frameA84 : FrameOriginal writes85 baseA a84 :=
    prepend_frame_original written84 writes84 baseA s a84 outsideA result84.originalFrame
  have frameB84 : FrameCandidate writes85 baseB b84 :=
    prepend_frame_candidate written84 writes84 baseB t b84 outsideB result84.candidateFrame
  obtain ⟨a85,b85,result85⟩ := pairedStage85 rest bounds a84 b84
    caps.vmm_4 caps.vbmm_1 caps.candidate_vmm_4 caps.candidate_vbmm_1 caps.vbmm_10 caps.candidate_vbmm_10
    (agree84 ⟨"vmm_4","candidate_vmm_4",262144⟩ (by decide +kernel))
    (agree84 ⟨"vbmm_1","candidate_vbmm_1",262144⟩ (by decide +kernel))
  have agree85 : ReadsAgree active86 a85 b85 :=
    prepend written85 active85 (by decide +kernel) (by decide +kernel) a84 b84 a85 b85
      agree84 result85.sameResult result85.originalFrame result85.candidateFrame
  have frameA85 : FrameOriginal writes86 baseA a85 :=
    prepend_frame_original written85 writes85 baseA a84 a85 frameA84 result85.originalFrame
  have frameB85 : FrameCandidate writes86 baseB b85 :=
    prepend_frame_candidate written85 writes85 baseB b84 b85 frameB84 result85.candidateFrame
  obtain ⟨a86,b86,result86⟩ := pairedStage86 rest bounds a85 b85
    caps.vbmm_10 caps.candidate_vbmm_10 caps.vto_copy_29 caps.candidate_vto_copy_29
    (agree85 ⟨"vbmm_10","candidate_vbmm_10",131072⟩ (by decide +kernel))
  have agree86 : ReadsAgree active87 a86 b86 :=
    prepend written86 active86 (by decide +kernel) (by decide +kernel) a85 b85 a86 b86
      agree85 result86.sameResult result86.originalFrame result86.candidateFrame
  have frameA86 : FrameOriginal writes87 baseA a86 :=
    prepend_frame_original written86 writes86 baseA a85 a86 frameA85 result86.originalFrame
  have frameB86 : FrameCandidate writes87 baseB b86 :=
    prepend_frame_candidate written86 writes86 baseB b85 b86 frameB85 result86.candidateFrame
  obtain ⟨a87,b87,result87⟩ := pairedStage87 rest bounds a86 b86
    caps.vsoftmax caps.vto_copy_29 caps.candidate_vsoftmax caps.candidate_vto_copy_29 caps.vsoftmax_backward_data_1 caps.candidate_vsoftmax_backward_data_1
    (agree86 ⟨"vsoftmax","candidate_vsoftmax",131072⟩ (by decide +kernel))
    (agree86 ⟨"vto_copy_29","candidate_vto_copy_29",131072⟩ (by decide +kernel))
  have agree87 : ReadsAgree active88 a87 b87 :=
    prepend written87 active87 (by decide +kernel) (by decide +kernel) a86 b86 a87 b87
      agree86 result87.sameResult result87.originalFrame result87.candidateFrame
  have frameA87 : FrameOriginal writes88 baseA a87 :=
    prepend_frame_original written87 writes87 baseA a86 a87 frameA86 result87.originalFrame
  have frameB87 : FrameCandidate writes88 baseB b87 :=
    prepend_frame_candidate written87 writes87 baseB b86 b87 frameB86 result87.candidateFrame
  obtain ⟨a88,b88,result88⟩ := pairedStage88 rest bounds a87 b87
    caps.vgt caps.vsoftmax_backward_data_1 caps.candidate_vgt caps.candidate_vsoftmax_backward_data_1 caps.vmasked_fill_5 caps.candidate_vmasked_fill_5
    (agree87 ⟨"vgt","candidate_vgt",16384⟩ (by decide +kernel))
    (agree87 ⟨"vsoftmax_backward_data_1","candidate_vsoftmax_backward_data_1",131072⟩ (by decide +kernel))
  have agree88 : ReadsAgree active89 a88 b88 :=
    prepend written88 active88 (by decide +kernel) (by decide +kernel) a87 b87 a88 b88
      agree87 result88.sameResult result88.originalFrame result88.candidateFrame
  have frameA88 : FrameOriginal writes89 baseA a88 :=
    prepend_frame_original written88 writes88 baseA a87 a88 frameA87 result88.originalFrame
  have frameB88 : FrameCandidate writes89 baseB b88 :=
    prepend_frame_candidate written88 writes88 baseB b87 b88 frameB87 result88.candidateFrame
  obtain ⟨a89,b89,result89⟩ := pairedStage89 rest bounds a88 b88
    caps.vmasked_fill_5 caps.candidate_vmasked_fill_5 caps.vmul_22 caps.candidate_vmul_22
    (agree88 ⟨"vmasked_fill_5","candidate_vmasked_fill_5",131072⟩ (by decide +kernel))
  have agree89 : ReadsAgree active90 a89 b89 :=
    prepend written89 active89 (by decide +kernel) (by decide +kernel) a88 b88 a89 b89
      agree88 result89.sameResult result89.originalFrame result89.candidateFrame
  have frameA89 : FrameOriginal writes90 baseA a89 :=
    prepend_frame_original written89 writes89 baseA a88 a89 frameA88 result89.originalFrame
  have frameB89 : FrameCandidate writes90 baseB b89 :=
    prepend_frame_candidate written89 writes89 baseB b88 b89 frameB88 result89.candidateFrame
  obtain ⟨a90,b90,result90⟩ := pairedStage90 rest bounds a89 b89
    caps.vto_copy_21 caps.vmul_22 caps.candidate_vto_copy_21 caps.candidate_vmul_22 caps.vbmm_11 caps.candidate_vbmm_11
    (agree89 ⟨"vto_copy_21","candidate_vto_copy_21",196608⟩ (by decide +kernel))
    (agree89 ⟨"vmul_22","candidate_vmul_22",131072⟩ (by decide +kernel))
  have agree90 : ReadsAgree active91 a90 b90 :=
    prepend written90 active90 (by decide +kernel) (by decide +kernel) a89 b89 a90 b90
      agree89 result90.sameResult result90.originalFrame result90.candidateFrame
  have frameA90 : FrameOriginal writes91 baseA a90 :=
    prepend_frame_original written90 writes90 baseA a89 a90 frameA89 result90.originalFrame
  have frameB90 : FrameCandidate writes91 baseB b90 :=
    prepend_frame_candidate written90 writes90 baseB b89 b90 frameB89 result90.candidateFrame
  exact ⟨a90,b90,result84.originalTrace.concat (result85.originalTrace.concat (result86.originalTrace.concat (result87.originalTrace.concat (result88.originalTrace.concat (result89.originalTrace.concat (result90.originalTrace)))))),
    result84.candidateTrace.concat (result85.candidateTrace.concat (result86.candidateTrace.concat (result87.candidateTrace.concat (result88.candidateTrace.concat (result89.candidateTrace.concat (result90.candidateTrace)))))),agree90,frameA90,frameB90⟩

#axiomsClean executeBlock84

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
