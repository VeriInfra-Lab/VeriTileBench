import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block140
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage147
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage148
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage149
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage150
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage151
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage152
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage153

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active148 := written147 :: active147
def writes148 := written147 :: writes147
def active149 := written148 :: active148
def writes149 := written148 :: writes148
def active150 := written149 :: active149
def writes150 := written149 :: writes149
def active151 := written150 :: active150
def writes151 := written150 :: writes150
def active152 := written151 :: active151
def writes152 := written151 :: writes151
def active153 := written152 :: active152
def writes153 := written152 :: writes152
def active154 := written153 :: active153
def writes154 := written153 :: writes153

theorem executeBlock147 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active147 s t)
    (outsideA : FrameOriginal writes147 baseA s) (outsideB : FrameCandidate writes147 baseB t) :
    ∃ a b, Trace (model rest) bounds (original147.surfaceBody ++ original148.surfaceBody ++ original149.surfaceBody ++ original150.surfaceBody ++ original151.surfaceBody ++ original152.surfaceBody ++ original153.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate147.surfaceBody ++ candidate148.surfaceBody ++ candidate149.surfaceBody ++ candidate150.surfaceBody ++ candidate151.surfaceBody ++ candidate152.surfaceBody ++ candidate153.surfaceBody) t b ∧
      ReadsAgree active154 a b ∧ FrameOriginal writes154 baseA a ∧ FrameCandidate writes154 baseB b := by
  obtain ⟨a147,b147,result147⟩ := pairedStage147 rest bounds s t
    caps.vto_copy_34 caps.vto_copy_1 caps.candidate_vto_copy_34 caps.candidate_vto_copy_1 caps.vmul_38 caps.candidate_vmul_38
    (related ⟨"vto_copy_34","candidate_vto_copy_34",65536⟩ (by decide +kernel))
    (related ⟨"vto_copy_1","candidate_vto_copy_1",256⟩ (by decide +kernel))
  have agree147 : ReadsAgree active148 a147 b147 :=
    prepend written147 active147 (by decide +kernel) (by decide +kernel) s t a147 b147
      related result147.sameResult result147.originalFrame result147.candidateFrame
  have frameA147 : FrameOriginal writes148 baseA a147 :=
    prepend_frame_original written147 writes147 baseA s a147 outsideA result147.originalFrame
  have frameB147 : FrameCandidate writes148 baseB b147 :=
    prepend_frame_candidate written147 writes147 baseB t b147 outsideB result147.candidateFrame
  obtain ⟨a148,b148,result148⟩ := pairedStage148 rest bounds a147 b147
    caps.vmul_38 caps.vto_copy_16 caps.candidate_vmul_38 caps.candidate_vto_copy_16 caps.vmul_39 caps.candidate_vmul_39
    (agree147 ⟨"vmul_38","candidate_vmul_38",65536⟩ (by decide +kernel))
    (agree147 ⟨"vto_copy_16","candidate_vto_copy_16",65536⟩ (by decide +kernel))
  have agree148 : ReadsAgree active149 a148 b148 :=
    prepend written148 active148 (by decide +kernel) (by decide +kernel) a147 b147 a148 b148
      agree147 result148.sameResult result148.originalFrame result148.candidateFrame
  have frameA148 : FrameOriginal writes149 baseA a148 :=
    prepend_frame_original written148 writes148 baseA a147 a148 frameA147 result148.originalFrame
  have frameB148 : FrameCandidate writes149 baseB b148 :=
    prepend_frame_candidate written148 writes148 baseB b147 b148 frameB147 result148.candidateFrame
  obtain ⟨a149,b149,result149⟩ := pairedStage149 rest bounds a148 b148
    caps.vmul_38 caps.vrsqrt caps.candidate_vmul_38 caps.candidate_vrsqrt caps.vmul_40 caps.candidate_vmul_40
    (agree148 ⟨"vmul_38","candidate_vmul_38",65536⟩ (by decide +kernel))
    (agree148 ⟨"vrsqrt","candidate_vrsqrt",256⟩ (by decide +kernel))
  have agree149 : ReadsAgree active150 a149 b149 :=
    prepend written149 active149 (by decide +kernel) (by decide +kernel) a148 b148 a149 b149
      agree148 result149.sameResult result149.originalFrame result149.candidateFrame
  have frameA149 : FrameOriginal writes150 baseA a149 :=
    prepend_frame_original written149 writes149 baseA a148 a149 frameA148 result149.originalFrame
  have frameB149 : FrameCandidate writes150 baseB b149 :=
    prepend_frame_candidate written149 writes149 baseB b148 b149 frameB148 result149.candidateFrame
  obtain ⟨a150,b150,result150⟩ := pairedStage150 rest bounds a149 b149
    caps.vmul_39 caps.candidate_vmul_39 caps.vsum_3 caps.candidate_vsum_3
    (agree149 ⟨"vmul_39","candidate_vmul_39",65536⟩ (by decide +kernel))
  have agree150 : ReadsAgree active151 a150 b150 :=
    prepend written150 active150 (by decide +kernel) (by decide +kernel) a149 b149 a150 b150
      agree149 result150.sameResult result150.originalFrame result150.candidateFrame
  have frameA150 : FrameOriginal writes151 baseA a150 :=
    prepend_frame_original written150 writes150 baseA a149 a150 frameA149 result150.originalFrame
  have frameB150 : FrameCandidate writes151 baseB b150 :=
    prepend_frame_candidate written150 writes150 baseB b149 b150 frameB149 result150.candidateFrame
  obtain ⟨a151,b151,result151⟩ := pairedStage151 rest bounds a150 b150
    caps.vrsqrt caps.candidate_vrsqrt caps.vpow_5 caps.candidate_vpow_5
    (agree150 ⟨"vrsqrt","candidate_vrsqrt",256⟩ (by decide +kernel))
  have agree151 : ReadsAgree active152 a151 b151 :=
    prepend written151 active151 (by decide +kernel) (by decide +kernel) a150 b150 a151 b151
      agree150 result151.sameResult result151.originalFrame result151.candidateFrame
  have frameA151 : FrameOriginal writes152 baseA a151 :=
    prepend_frame_original written151 writes151 baseA a150 a151 frameA150 result151.originalFrame
  have frameB151 : FrameCandidate writes152 baseB b151 :=
    prepend_frame_candidate written151 writes151 baseB b150 b151 frameB150 result151.candidateFrame
  obtain ⟨a152,b152,result152⟩ := pairedStage152 rest bounds a151 b151
    caps.vsum_3 caps.candidate_vsum_3 caps.vmul_41 caps.candidate_vmul_41
    (agree151 ⟨"vsum_3","candidate_vsum_3",256⟩ (by decide +kernel))
  have agree152 : ReadsAgree active153 a152 b152 :=
    prepend written152 active152 (by decide +kernel) (by decide +kernel) a151 b151 a152 b152
      agree151 result152.sameResult result152.originalFrame result152.candidateFrame
  have frameA152 : FrameOriginal writes153 baseA a152 :=
    prepend_frame_original written152 writes152 baseA a151 a152 frameA151 result152.originalFrame
  have frameB152 : FrameCandidate writes153 baseB b152 :=
    prepend_frame_candidate written152 writes152 baseB b151 b152 frameB151 result152.candidateFrame
  obtain ⟨a153,b153,result153⟩ := pairedStage153 rest bounds a152 b152
    caps.vmul_41 caps.vpow_5 caps.candidate_vmul_41 caps.candidate_vpow_5 caps.vmul_42 caps.candidate_vmul_42
    (agree152 ⟨"vmul_41","candidate_vmul_41",256⟩ (by decide +kernel))
    (agree152 ⟨"vpow_5","candidate_vpow_5",256⟩ (by decide +kernel))
  have agree153 : ReadsAgree active154 a153 b153 :=
    prepend written153 active153 (by decide +kernel) (by decide +kernel) a152 b152 a153 b153
      agree152 result153.sameResult result153.originalFrame result153.candidateFrame
  have frameA153 : FrameOriginal writes154 baseA a153 :=
    prepend_frame_original written153 writes153 baseA a152 a153 frameA152 result153.originalFrame
  have frameB153 : FrameCandidate writes154 baseB b153 :=
    prepend_frame_candidate written153 writes153 baseB b152 b153 frameB152 result153.candidateFrame
  exact ⟨a153,b153,result147.originalTrace.concat (result148.originalTrace.concat (result149.originalTrace.concat (result150.originalTrace.concat (result151.originalTrace.concat (result152.originalTrace.concat (result153.originalTrace)))))),
    result147.candidateTrace.concat (result148.candidateTrace.concat (result149.candidateTrace.concat (result150.candidateTrace.concat (result151.candidateTrace.concat (result152.candidateTrace.concat (result153.candidateTrace)))))),agree153,frameA153,frameB153⟩

#axiomsClean executeBlock147

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
