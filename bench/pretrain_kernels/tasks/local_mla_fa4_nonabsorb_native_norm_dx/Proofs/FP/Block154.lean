import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block147
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage154
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage155
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage156
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage157
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage158
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage159
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage160

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active155 := written154 :: active154
def writes155 := written154 :: writes154
def active156 := written155 :: active155
def writes156 := written155 :: writes155
def active157 := written156 :: active156
def writes157 := written156 :: writes156
def active158 := written157 :: active157
def writes158 := written157 :: writes157
def active159 := written158 :: active158
def writes159 := written158 :: writes158
def active160 := written159 :: active159
def writes160 := written159 :: writes159
def active161 := written160 :: active160
def writes161 := written160 :: writes160

theorem executeBlock154 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active154 s t)
    (outsideA : FrameOriginal writes154 baseA s) (outsideB : FrameCandidate writes154 baseB t) :
    ∃ a b, Trace (model rest) bounds (original154.surfaceBody ++ original155.surfaceBody ++ original156.surfaceBody ++ original157.surfaceBody ++ original158.surfaceBody ++ original159.surfaceBody ++ original160.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate154.surfaceBody ++ candidate155.surfaceBody ++ candidate156.surfaceBody ++ candidate157.surfaceBody ++ candidate158.surfaceBody ++ candidate159.surfaceBody ++ candidate160.surfaceBody) t b ∧
      ReadsAgree active161 a b ∧ FrameOriginal writes161 baseA a ∧ FrameCandidate writes161 baseB b := by
  obtain ⟨a154,b154,result154⟩ := pairedStage154 rest bounds s t
    caps.vmul_42 caps.candidate_vmul_42 caps.vdiv_1 caps.candidate_vdiv_1
    (related ⟨"vmul_42","candidate_vmul_42",256⟩ (by decide +kernel))
  have agree154 : ReadsAgree active155 a154 b154 :=
    prepend written154 active154 (by decide +kernel) (by decide +kernel) s t a154 b154
      related result154.sameResult result154.originalFrame result154.candidateFrame
  have frameA154 : FrameOriginal writes155 baseA a154 :=
    prepend_frame_original written154 writes154 baseA s a154 outsideA result154.originalFrame
  have frameB154 : FrameCandidate writes155 baseB b154 :=
    prepend_frame_candidate written154 writes154 baseB t b154 outsideB result154.candidateFrame
  obtain ⟨a155,b155,result155⟩ := pairedStage155 rest bounds a154 b154
    caps.vto_copy_16 caps.candidate_vto_copy_16 caps.vpow_6 caps.candidate_vpow_6
    (agree154 ⟨"vto_copy_16","candidate_vto_copy_16",65536⟩ (by decide +kernel))
  have agree155 : ReadsAgree active156 a155 b155 :=
    prepend written155 active155 (by decide +kernel) (by decide +kernel) a154 b154 a155 b155
      agree154 result155.sameResult result155.originalFrame result155.candidateFrame
  have frameA155 : FrameOriginal writes156 baseA a155 :=
    prepend_frame_original written155 writes155 baseA a154 a155 frameA154 result155.originalFrame
  have frameB155 : FrameCandidate writes156 baseB b155 :=
    prepend_frame_candidate written155 writes155 baseB b154 b155 frameB154 result155.candidateFrame
  obtain ⟨a156,b156,result156⟩ := pairedStage156 rest bounds a155 b155
    caps.vpow_6 caps.candidate_vpow_6 caps.vmul_43 caps.candidate_vmul_43
    (agree155 ⟨"vpow_6","candidate_vpow_6",65536⟩ (by decide +kernel))
  have agree156 : ReadsAgree active157 a156 b156 :=
    prepend written156 active156 (by decide +kernel) (by decide +kernel) a155 b155 a156 b156
      agree155 result156.sameResult result156.originalFrame result156.candidateFrame
  have frameA156 : FrameOriginal writes157 baseA a156 :=
    prepend_frame_original written156 writes156 baseA a155 a156 frameA155 result156.originalFrame
  have frameB156 : FrameCandidate writes157 baseB b156 :=
    prepend_frame_candidate written156 writes156 baseB b155 b156 frameB155 result156.candidateFrame
  obtain ⟨a157,b157,result157⟩ := pairedStage157 rest bounds a156 b156
    caps.vdiv_1 caps.vmul_43 caps.candidate_vdiv_1 caps.candidate_vmul_43 caps.vmul_44 caps.candidate_vmul_44
    (agree156 ⟨"vdiv_1","candidate_vdiv_1",65536⟩ (by decide +kernel))
    (agree156 ⟨"vmul_43","candidate_vmul_43",65536⟩ (by decide +kernel))
  have agree157 : ReadsAgree active158 a157 b157 :=
    prepend written157 active157 (by decide +kernel) (by decide +kernel) a156 b156 a157 b157
      agree156 result157.sameResult result157.originalFrame result157.candidateFrame
  have frameA157 : FrameOriginal writes158 baseA a157 :=
    prepend_frame_original written157 writes157 baseA a156 a157 frameA156 result157.originalFrame
  have frameB157 : FrameCandidate writes158 baseB b157 :=
    prepend_frame_candidate written157 writes157 baseB b156 b157 frameB156 result157.candidateFrame
  obtain ⟨a158,b158,result158⟩ := pairedStage158 rest bounds a157 b157
    caps.vmul_40 caps.vmul_44 caps.candidate_vmul_40 caps.candidate_vmul_44 caps.vadd_19 caps.candidate_vadd_19
    (agree157 ⟨"vmul_40","candidate_vmul_40",65536⟩ (by decide +kernel))
    (agree157 ⟨"vmul_44","candidate_vmul_44",65536⟩ (by decide +kernel))
  have agree158 : ReadsAgree active159 a158 b158 :=
    prepend written158 active158 (by decide +kernel) (by decide +kernel) a157 b157 a158 b158
      agree157 result158.sameResult result158.originalFrame result158.candidateFrame
  have frameA158 : FrameOriginal writes159 baseA a158 :=
    prepend_frame_original written158 writes158 baseA a157 a158 frameA157 result158.originalFrame
  have frameB158 : FrameCandidate writes159 baseB b158 :=
    prepend_frame_candidate written158 writes158 baseB b157 b158 frameB157 result158.candidateFrame
  obtain ⟨a159,b159,result159⟩ := pairedStage159 rest bounds a158 b158
    caps.vadd_19 caps.candidate_vadd_19 caps.vto_copy_35 caps.candidate_vto_copy_35
    (agree158 ⟨"vadd_19","candidate_vadd_19",65536⟩ (by decide +kernel))
  have agree159 : ReadsAgree active160 a159 b159 :=
    prepend written159 active159 (by decide +kernel) (by decide +kernel) a158 b158 a159 b159
      agree158 result159.sameResult result159.originalFrame result159.candidateFrame
  have frameA159 : FrameOriginal writes160 baseA a159 :=
    prepend_frame_original written159 writes159 baseA a158 a159 frameA158 result159.originalFrame
  have frameB159 : FrameCandidate writes160 baseB b159 :=
    prepend_frame_candidate written159 writes159 baseB b158 b159 frameB158 result159.candidateFrame
  obtain ⟨a160,b160,result160⟩ := pairedStage160 rest bounds a159 b159
    caps.vto_copy_35 caps.vto_copy caps.candidate_vto_copy_35 caps.candidate_vto_copy caps.vmm_7 caps.candidate_vmm_7
    (agree159 ⟨"vto_copy_35","candidate_vto_copy_35",65536⟩ (by decide +kernel))
    (agree159 ⟨"vto_copy","candidate_vto_copy",131072⟩ (by decide +kernel))
  have agree160 : ReadsAgree active161 a160 b160 :=
    prepend written160 active160 (by decide +kernel) (by decide +kernel) a159 b159 a160 b160
      agree159 result160.sameResult result160.originalFrame result160.candidateFrame
  have frameA160 : FrameOriginal writes161 baseA a160 :=
    prepend_frame_original written160 writes160 baseA a159 a160 frameA159 result160.originalFrame
  have frameB160 : FrameCandidate writes161 baseB b160 :=
    prepend_frame_candidate written160 writes160 baseB b159 b160 frameB159 result160.candidateFrame
  exact ⟨a160,b160,result154.originalTrace.concat (result155.originalTrace.concat (result156.originalTrace.concat (result157.originalTrace.concat (result158.originalTrace.concat (result159.originalTrace.concat (result160.originalTrace)))))),
    result154.candidateTrace.concat (result155.candidateTrace.concat (result156.candidateTrace.concat (result157.candidateTrace.concat (result158.candidateTrace.concat (result159.candidateTrace.concat (result160.candidateTrace)))))),agree160,frameA160,frameB160⟩

#axiomsClean executeBlock154

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
