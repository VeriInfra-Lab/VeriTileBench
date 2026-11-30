import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block133
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage140
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage141
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage142
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage143
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage144
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage145
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage146

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active141 := written140 :: active140
def writes141 := written140 :: writes140
def active142 := written141 :: active141
def writes142 := written141 :: writes141
def active143 := written142 :: active142
def writes143 := written142 :: writes142
def active144 := written143 :: active143
def writes144 := written143 :: writes143
def active145 := written144 :: active144
def writes145 := written144 :: writes144
def active146 := written145 :: active145
def writes146 := written145 :: writes145
def active147 := written146 :: active146
def writes147 := written146 :: writes146

theorem executeBlock140 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active140 s t)
    (outsideA : FrameOriginal writes140 baseA s) (outsideB : FrameCandidate writes140 baseB t) :
    ∃ a b, Trace (model rest) bounds (original140.surfaceBody ++ original141.surfaceBody ++ original142.surfaceBody ++ original143.surfaceBody ++ original144.surfaceBody ++ original145.surfaceBody ++ original146.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate140.surfaceBody ++ candidate141.surfaceBody ++ candidate142.surfaceBody ++ candidate143.surfaceBody ++ candidate144.surfaceBody ++ candidate145.surfaceBody ++ candidate146.surfaceBody) t b ∧
      ReadsAgree active147 a b ∧ FrameOriginal writes147 baseA a ∧ FrameCandidate writes147 baseB b := by
  obtain ⟨a140,b140,result140⟩ := pairedStage140 rest bounds s t
    caps.vdiv caps.vmul_36 caps.candidate_vdiv caps.candidate_vmul_36 caps.vmul_37 caps.candidate_vmul_37
    (related ⟨"vdiv","candidate_vdiv",65536⟩ (by decide +kernel))
    (related ⟨"vmul_36","candidate_vmul_36",65536⟩ (by decide +kernel))
  have agree140 : ReadsAgree active141 a140 b140 :=
    prepend written140 active140 (by decide +kernel) (by decide +kernel) s t a140 b140
      related result140.sameResult result140.originalFrame result140.candidateFrame
  have frameA140 : FrameOriginal writes141 baseA a140 :=
    prepend_frame_original written140 writes140 baseA s a140 outsideA result140.originalFrame
  have frameB140 : FrameCandidate writes141 baseB b140 :=
    prepend_frame_candidate written140 writes140 baseB t b140 outsideB result140.candidateFrame
  obtain ⟨a141,b141,result141⟩ := pairedStage141 rest bounds a140 b140
    caps.vmul_33 caps.vmul_37 caps.candidate_vmul_33 caps.candidate_vmul_37 caps.vadd_18 caps.candidate_vadd_18
    (agree140 ⟨"vmul_33","candidate_vmul_33",65536⟩ (by decide +kernel))
    (agree140 ⟨"vmul_37","candidate_vmul_37",65536⟩ (by decide +kernel))
  have agree141 : ReadsAgree active142 a141 b141 :=
    prepend written141 active141 (by decide +kernel) (by decide +kernel) a140 b140 a141 b141
      agree140 result141.sameResult result141.originalFrame result141.candidateFrame
  have frameA141 : FrameOriginal writes142 baseA a141 :=
    prepend_frame_original written141 writes141 baseA a140 a141 frameA140 result141.originalFrame
  have frameB141 : FrameCandidate writes142 baseB b141 :=
    prepend_frame_candidate written141 writes141 baseB b140 b141 frameB140 result141.candidateFrame
  obtain ⟨a142,b142,result142⟩ := pairedStage142 rest bounds a141 b141
    caps.vadd_18 caps.candidate_vadd_18 caps.vto_copy_33 caps.candidate_vto_copy_33
    (agree141 ⟨"vadd_18","candidate_vadd_18",65536⟩ (by decide +kernel))
  have agree142 : ReadsAgree active143 a142 b142 :=
    prepend written142 active142 (by decide +kernel) (by decide +kernel) a141 b141 a142 b142
      agree141 result142.sameResult result142.originalFrame result142.candidateFrame
  have frameA142 : FrameOriginal writes143 baseA a142 :=
    prepend_frame_original written142 writes142 baseA a141 a142 frameA141 result142.originalFrame
  have frameB142 : FrameCandidate writes143 baseB b142 :=
    prepend_frame_candidate written142 writes142 baseB b141 b142 frameB141 result142.candidateFrame
  obtain ⟨a143,b143,result143⟩ := pairedStage143 rest bounds a142 b142
    caps.vto_copy_33 caps.vadd_16 caps.candidate_vto_copy_33 caps.candidate_vadd_16 caps.vcat_6 caps.candidate_vcat_6
    (agree142 ⟨"vto_copy_33","candidate_vto_copy_33",65536⟩ (by decide +kernel))
    (agree142 ⟨"vadd_16","candidate_vadd_16",16384⟩ (by decide +kernel))
  have agree143 : ReadsAgree active144 a143 b143 :=
    prepend written143 active143 (by decide +kernel) (by decide +kernel) a142 b142 a143 b143
      agree142 result143.sameResult result143.originalFrame result143.candidateFrame
  have frameA143 : FrameOriginal writes144 baseA a143 :=
    prepend_frame_original written143 writes143 baseA a142 a143 frameA142 result143.originalFrame
  have frameB143 : FrameCandidate writes144 baseB b143 :=
    prepend_frame_candidate written143 writes143 baseB b142 b143 frameB142 result143.candidateFrame
  obtain ⟨a144,b144,result144⟩ := pairedStage144 rest bounds a143 b143
    caps.vcat_6 caps.vto_copy_3 caps.candidate_vcat_6 caps.candidate_vto_copy_3 caps.vmm_5 caps.candidate_vmm_5
    (agree143 ⟨"vcat_6","candidate_vcat_6",81920⟩ (by decide +kernel))
    (agree143 ⟨"vto_copy_3","candidate_vto_copy_3",163840⟩ (by decide +kernel))
  have agree144 : ReadsAgree active145 a144 b144 :=
    prepend written144 active144 (by decide +kernel) (by decide +kernel) a143 b143 a144 b144
      agree143 result144.sameResult result144.originalFrame result144.candidateFrame
  have frameA144 : FrameOriginal writes145 baseA a144 :=
    prepend_frame_original written144 writes144 baseA a143 a144 frameA143 result144.originalFrame
  have frameB144 : FrameCandidate writes145 baseB b144 :=
    prepend_frame_candidate written144 writes144 baseB b143 b144 frameB143 result144.candidateFrame
  obtain ⟨a145,b145,result145⟩ := pairedStage145 rest bounds a144 b144
    caps.vcat_5 caps.vto_copy_2 caps.candidate_vcat_5 caps.candidate_vto_copy_2 caps.vmm_6 caps.candidate_vmm_6
    (agree144 ⟨"vcat_5","candidate_vcat_5",393216⟩ (by decide +kernel))
    (agree144 ⟨"vto_copy_2","candidate_vto_copy_2",393216⟩ (by decide +kernel))
  have agree145 : ReadsAgree active146 a145 b145 :=
    prepend written145 active145 (by decide +kernel) (by decide +kernel) a144 b144 a145 b145
      agree144 result145.sameResult result145.originalFrame result145.candidateFrame
  have frameA145 : FrameOriginal writes146 baseA a145 :=
    prepend_frame_original written145 writes145 baseA a144 a145 frameA144 result145.originalFrame
  have frameB145 : FrameCandidate writes146 baseB b145 :=
    prepend_frame_candidate written145 writes145 baseB b144 b145 frameB144 result145.candidateFrame
  obtain ⟨a146,b146,result146⟩ := pairedStage146 rest bounds a145 b145
    caps.vmm_6 caps.candidate_vmm_6 caps.vto_copy_34 caps.candidate_vto_copy_34
    (agree145 ⟨"vmm_6","candidate_vmm_6",65536⟩ (by decide +kernel))
  have agree146 : ReadsAgree active147 a146 b146 :=
    prepend written146 active146 (by decide +kernel) (by decide +kernel) a145 b145 a146 b146
      agree145 result146.sameResult result146.originalFrame result146.candidateFrame
  have frameA146 : FrameOriginal writes147 baseA a146 :=
    prepend_frame_original written146 writes146 baseA a145 a146 frameA145 result146.originalFrame
  have frameB146 : FrameCandidate writes147 baseB b146 :=
    prepend_frame_candidate written146 writes146 baseB b145 b146 frameB145 result146.candidateFrame
  exact ⟨a146,b146,result140.originalTrace.concat (result141.originalTrace.concat (result142.originalTrace.concat (result143.originalTrace.concat (result144.originalTrace.concat (result145.originalTrace.concat (result146.originalTrace)))))),
    result140.candidateTrace.concat (result141.candidateTrace.concat (result142.candidateTrace.concat (result143.candidateTrace.concat (result144.candidateTrace.concat (result145.candidateTrace.concat (result146.candidateTrace)))))),agree146,frameA146,frameB146⟩

#axiomsClean executeBlock140

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
