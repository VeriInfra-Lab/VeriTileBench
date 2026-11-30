import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Block028
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage035
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage036
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage037
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage038
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage039
import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Stage040

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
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

theorem executeBlock35 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active35 s t)
    (outsideA : FrameOriginal writes35 baseA s) (outsideB : FrameCandidate writes35 baseB t) :
    ∃ a b, Trace (model rest) bounds (original35.surfaceBody ++ original36.surfaceBody ++ original37.surfaceBody ++ original38.surfaceBody ++ original39.surfaceBody ++ original40.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody) t b ∧
      ReadsAgree active41 a b ∧ FrameOriginal writes41 baseA a ∧ FrameCandidate writes41 baseB b := by
  obtain ⟨a35,b35,result35⟩ := pairedStage35 rest bounds s t
    caps.vto_copy caps.candidate_vto_copy caps.vpow_3 caps.candidate_vpow_3
    (related ⟨"vto_copy","candidate_vto_copy",134217728⟩ (by decide +kernel))
  have agree35 : ReadsAgree active36 a35 b35 :=
    prepend written35 active35 (by decide +kernel) (by decide +kernel) s t a35 b35
      related result35.sameResult result35.originalFrame result35.candidateFrame
  have frameA35 : FrameOriginal writes36 baseA a35 :=
    prepend_frame_original written35 writes35 baseA s a35 outsideA result35.originalFrame
  have frameB35 : FrameCandidate writes36 baseB b35 :=
    prepend_frame_candidate written35 writes35 baseB t b35 outsideB result35.candidateFrame
  obtain ⟨a36,b36,result36⟩ := pairedStage36 rest bounds a35 b35
    caps.vpow_3 caps.candidate_vpow_3 caps.vmul_14 caps.candidate_vmul_14
    (agree35 ⟨"vpow_3","candidate_vpow_3",134217728⟩ (by decide +kernel))
  have agree36 : ReadsAgree active37 a36 b36 :=
    prepend written36 active36 (by decide +kernel) (by decide +kernel) a35 b35 a36 b36
      agree35 result36.sameResult result36.originalFrame result36.candidateFrame
  have frameA36 : FrameOriginal writes37 baseA a36 :=
    prepend_frame_original written36 writes36 baseA a35 a36 frameA35 result36.originalFrame
  have frameB36 : FrameCandidate writes37 baseB b36 :=
    prepend_frame_candidate written36 writes36 baseB b35 b36 frameB35 result36.candidateFrame
  obtain ⟨a37,b37,result37⟩ := pairedStage37 rest bounds a36 b36
    caps.vdiv caps.vmul_14 caps.candidate_vdiv caps.candidate_vmul_14 caps.vmul_15 caps.candidate_vmul_15
    (agree36 ⟨"vdiv","candidate_vdiv",134217728⟩ (by decide +kernel))
    (agree36 ⟨"vmul_14","candidate_vmul_14",134217728⟩ (by decide +kernel))
  have agree37 : ReadsAgree active38 a37 b37 :=
    prepend written37 active37 (by decide +kernel) (by decide +kernel) a36 b36 a37 b37
      agree36 result37.sameResult result37.originalFrame result37.candidateFrame
  have frameA37 : FrameOriginal writes38 baseA a37 :=
    prepend_frame_original written37 writes37 baseA a36 a37 frameA36 result37.originalFrame
  have frameB37 : FrameCandidate writes38 baseB b37 :=
    prepend_frame_candidate written37 writes37 baseB b36 b37 frameB36 result37.candidateFrame
  obtain ⟨a38,b38,result38⟩ := pairedStage38 rest bounds a37 b37
    caps.vadd_6 caps.vmul_15 caps.candidate_vadd_6 caps.candidate_vmul_15 caps.vadd_7 caps.candidate_vadd_7
    (agree37 ⟨"vadd_6","candidate_vadd_6",134217728⟩ (by decide +kernel))
    (agree37 ⟨"vmul_15","candidate_vmul_15",134217728⟩ (by decide +kernel))
  have agree38 : ReadsAgree active39 a38 b38 :=
    prepend written38 active38 (by decide +kernel) (by decide +kernel) a37 b37 a38 b38
      agree37 result38.sameResult result38.originalFrame result38.candidateFrame
  have frameA38 : FrameOriginal writes39 baseA a38 :=
    prepend_frame_original written38 writes38 baseA a37 a38 frameA37 result38.originalFrame
  have frameB38 : FrameCandidate writes39 baseB b38 :=
    prepend_frame_candidate written38 writes38 baseB b37 b38 frameB37 result38.candidateFrame
  obtain ⟨a39,b39,result39⟩ := pairedStage39 rest bounds a38 b38
    caps.vadd_7 caps.candidate_vadd_7 caps.vto_copy_3 caps.candidate_vto_copy_3
    (agree38 ⟨"vadd_7","candidate_vadd_7",134217728⟩ (by decide +kernel))
  have agree39 : ReadsAgree active40 a39 b39 :=
    prepend written39 active39 (by decide +kernel) (by decide +kernel) a38 b38 a39 b39
      agree38 result39.sameResult result39.originalFrame result39.candidateFrame
  have frameA39 : FrameOriginal writes40 baseA a39 :=
    prepend_frame_original written39 writes39 baseA a38 a39 frameA38 result39.originalFrame
  have frameB39 : FrameCandidate writes40 baseB b39 :=
    prepend_frame_candidate written39 writes39 baseB b38 b39 frameB38 result39.candidateFrame
  obtain ⟨a40,b40,result40⟩ := pairedStage40 rest bounds a39 b39
    caps.vto_copy_3 caps.candidate_vto_copy_3 caps.out
    (agree39 ⟨"vto_copy_3","candidate_vto_copy_3",134217728⟩ (by decide +kernel))
  have agree40 : ReadsAgree active41 a40 b40 :=
    prepend written40 active40 (by decide +kernel) (by decide +kernel) a39 b39 a40 b40
      agree39 result40.sameResult result40.originalFrame result40.candidateFrame
  have frameA40 : FrameOriginal writes41 baseA a40 :=
    prepend_frame_original written40 writes40 baseA a39 a40 frameA39 result40.originalFrame
  have frameB40 : FrameCandidate writes41 baseB b40 :=
    prepend_frame_candidate written40 writes40 baseB b39 b40 frameB39 result40.candidateFrame
  exact ⟨a40,b40,result35.originalTrace.concat (result36.originalTrace.concat (result37.originalTrace.concat (result38.originalTrace.concat (result39.originalTrace.concat (result40.originalTrace))))),
    result35.candidateTrace.concat (result36.candidateTrace.concat (result37.candidateTrace.concat (result38.candidateTrace.concat (result39.candidateTrace.concat (result40.candidateTrace))))),agree40,frameA40,frameB40⟩

#axiomsClean executeBlock35

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
