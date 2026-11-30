import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block028
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage035
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage036
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage037
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage038
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage039
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage040
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage041

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active36 := written35 :: active35
def writes36 := written35 :: writes35
def active37 := written36 :: active36
def writes37 := written36 :: writes36
def active38 := written37 :: active37
def writes38 := written37 :: writes37
def active39 := written38 :: active38
def writes39 := written38 :: writes38
def active40 := written39 :: active39
def writes40 := written39 :: writes39
def active41 := written40 :: active40
def writes41 := written40 :: writes40
def active42 := written41 :: active41
def writes42 := written41 :: writes41

theorem executeBlock35 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active35 s t)
    (outsideA : FrameOriginal writes35 baseA s) (outsideB : FrameCandidate writes35 baseB t) :
    ∃ a b, Trace (model rest) bounds (original35.surfaceBody ++ original36.surfaceBody ++ original37.surfaceBody ++ original38.surfaceBody ++ original39.surfaceBody ++ original40.surfaceBody ++ original41.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody) t b ∧
      ReadsAgree active42 a b ∧ FrameOriginal writes42 baseA a ∧ FrameCandidate writes42 baseB b := by
  obtain ⟨a35,b35,result35⟩ := pairedStage35 rest bounds s t
    caps.vmm_1 caps.candidate_vmm_1 caps.vmul_11 caps.candidate_vmul_11
    (related ⟨"vmm_1","candidate_vmm_1",393216⟩ (by decide +kernel))
  have agree35 : ReadsAgree active36 a35 b35 :=
    prepend written35 active35 (by decide +kernel) (by decide +kernel) s t a35 b35
      related result35.sameResult result35.originalFrame result35.candidateFrame
  have frameA35 : FrameOriginal writes36 baseA a35 :=
    prepend_frame_original written35 writes35 baseA s a35 outsideA result35.originalFrame
  have frameB35 : FrameCandidate writes36 baseB b35 :=
    prepend_frame_candidate written35 writes35 baseB t b35 outsideB result35.candidateFrame
  obtain ⟨a36,b36,result36⟩ := pairedStage36 rest bounds a35 b35
    caps.vmm_1 caps.candidate_vmm_1 caps.vmul_12 caps.candidate_vmul_12
    (agree35 ⟨"vmm_1","candidate_vmm_1",393216⟩ (by decide +kernel))
  have agree36 : ReadsAgree active37 a36 b36 :=
    prepend written36 active36 (by decide +kernel) (by decide +kernel) a35 b35 a36 b36
      agree35 result36.sameResult result36.originalFrame result36.candidateFrame
  have frameA36 : FrameOriginal writes37 baseA a36 :=
    prepend_frame_original written36 writes36 baseA a35 a36 frameA35 result36.originalFrame
  have frameB36 : FrameCandidate writes37 baseB b36 :=
    prepend_frame_candidate written36 writes36 baseB b35 b36 frameB35 result36.candidateFrame
  obtain ⟨a37,b37,result37⟩ := pairedStage37 rest bounds a36 b36
    caps.vmul_11 caps.vmul_12 caps.candidate_vmul_11 caps.candidate_vmul_12 caps.vsub caps.candidate_vsub
    (agree36 ⟨"vmul_11","candidate_vmul_11",65536⟩ (by decide +kernel))
    (agree36 ⟨"vmul_12","candidate_vmul_12",65536⟩ (by decide +kernel))
  have agree37 : ReadsAgree active38 a37 b37 :=
    prepend written37 active37 (by decide +kernel) (by decide +kernel) a36 b36 a37 b37
      agree36 result37.sameResult result37.originalFrame result37.candidateFrame
  have frameA37 : FrameOriginal writes38 baseA a37 :=
    prepend_frame_original written37 writes37 baseA a36 a37 frameA36 result37.originalFrame
  have frameB37 : FrameCandidate writes38 baseB b37 :=
    prepend_frame_candidate written37 writes37 baseB b36 b37 frameB36 result37.candidateFrame
  obtain ⟨a38,b38,result38⟩ := pairedStage38 rest bounds a37 b37
    caps.vmm_1 caps.candidate_vmm_1 caps.vmul_13 caps.candidate_vmul_13
    (agree37 ⟨"vmm_1","candidate_vmm_1",393216⟩ (by decide +kernel))
  have agree38 : ReadsAgree active39 a38 b38 :=
    prepend written38 active38 (by decide +kernel) (by decide +kernel) a37 b37 a38 b38
      agree37 result38.sameResult result38.originalFrame result38.candidateFrame
  have frameA38 : FrameOriginal writes39 baseA a38 :=
    prepend_frame_original written38 writes38 baseA a37 a38 frameA37 result38.originalFrame
  have frameB38 : FrameCandidate writes39 baseB b38 :=
    prepend_frame_candidate written38 writes38 baseB b37 b38 frameB37 result38.candidateFrame
  obtain ⟨a39,b39,result39⟩ := pairedStage39 rest bounds a38 b38
    caps.vmm_1 caps.candidate_vmm_1 caps.vmul_14 caps.candidate_vmul_14
    (agree38 ⟨"vmm_1","candidate_vmm_1",393216⟩ (by decide +kernel))
  have agree39 : ReadsAgree active40 a39 b39 :=
    prepend written39 active39 (by decide +kernel) (by decide +kernel) a38 b38 a39 b39
      agree38 result39.sameResult result39.originalFrame result39.candidateFrame
  have frameA39 : FrameOriginal writes40 baseA a39 :=
    prepend_frame_original written39 writes39 baseA a38 a39 frameA38 result39.originalFrame
  have frameB39 : FrameCandidate writes40 baseB b39 :=
    prepend_frame_candidate written39 writes39 baseB b38 b39 frameB38 result39.candidateFrame
  obtain ⟨a40,b40,result40⟩ := pairedStage40 rest bounds a39 b39
    caps.vmul_13 caps.vmul_14 caps.candidate_vmul_13 caps.candidate_vmul_14 caps.vadd_4 caps.candidate_vadd_4
    (agree39 ⟨"vmul_13","candidate_vmul_13",65536⟩ (by decide +kernel))
    (agree39 ⟨"vmul_14","candidate_vmul_14",65536⟩ (by decide +kernel))
  have agree40 : ReadsAgree active41 a40 b40 :=
    prepend written40 active40 (by decide +kernel) (by decide +kernel) a39 b39 a40 b40
      agree39 result40.sameResult result40.originalFrame result40.candidateFrame
  have frameA40 : FrameOriginal writes41 baseA a40 :=
    prepend_frame_original written40 writes40 baseA a39 a40 frameA39 result40.originalFrame
  have frameB40 : FrameCandidate writes41 baseB b40 :=
    prepend_frame_candidate written40 writes40 baseB b39 b40 frameB39 result40.candidateFrame
  obtain ⟨a41,b41,result41⟩ := pairedStage41 rest bounds a40 b40
    caps.vsub caps.vadd_4 caps.candidate_vsub caps.candidate_vadd_4 caps.vcat caps.candidate_vcat
    (agree40 ⟨"vsub","candidate_vsub",65536⟩ (by decide +kernel))
    (agree40 ⟨"vadd_4","candidate_vadd_4",65536⟩ (by decide +kernel))
  have agree41 : ReadsAgree active42 a41 b41 :=
    prepend written41 active41 (by decide +kernel) (by decide +kernel) a40 b40 a41 b41
      agree40 result41.sameResult result41.originalFrame result41.candidateFrame
  have frameA41 : FrameOriginal writes42 baseA a41 :=
    prepend_frame_original written41 writes41 baseA a40 a41 frameA40 result41.originalFrame
  have frameB41 : FrameCandidate writes42 baseB b41 :=
    prepend_frame_candidate written41 writes41 baseB b40 b41 frameB40 result41.candidateFrame
  exact ⟨a41,b41,result35.originalTrace.concat (result36.originalTrace.concat (result37.originalTrace.concat (result38.originalTrace.concat (result39.originalTrace.concat (result40.originalTrace.concat (result41.originalTrace)))))),
    result35.candidateTrace.concat (result36.candidateTrace.concat (result37.candidateTrace.concat (result38.candidateTrace.concat (result39.candidateTrace.concat (result40.candidateTrace.concat (result41.candidateTrace)))))),agree41,frameA41,frameB41⟩

#axiomsClean executeBlock35

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
