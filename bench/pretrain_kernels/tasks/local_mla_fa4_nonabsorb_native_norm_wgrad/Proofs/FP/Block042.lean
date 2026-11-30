import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block035
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage042
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage043
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage044
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage045
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage046
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage047
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage048

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active43 := written42 :: active42
def writes43 := written42 :: writes42
def active44 := written43 :: active43
def writes44 := written43 :: writes43
def active45 := written44 :: active44
def writes45 := written44 :: writes44
def active46 := written45 :: active45
def writes46 := written45 :: writes45
def active47 := written46 :: active46
def writes47 := written46 :: writes46
def active48 := written47 :: active47
def writes48 := written47 :: writes47
def active49 := written48 :: active48
def writes49 := written48 :: writes48

theorem executeBlock42 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active42 s t)
    (outsideA : FrameOriginal writes42 baseA s) (outsideB : FrameCandidate writes42 baseB t) :
    ∃ a b, Trace (model rest) bounds (original42.surfaceBody ++ original43.surfaceBody ++ original44.surfaceBody ++ original45.surfaceBody ++ original46.surfaceBody ++ original47.surfaceBody ++ original48.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate42.surfaceBody ++ candidate43.surfaceBody ++ candidate44.surfaceBody ++ candidate45.surfaceBody ++ candidate46.surfaceBody ++ candidate47.surfaceBody ++ candidate48.surfaceBody) t b ∧
      ReadsAgree active49 a b ∧ FrameOriginal writes49 baseA a ∧ FrameCandidate writes49 baseB b := by
  obtain ⟨a42,b42,result42⟩ := pairedStage42 rest bounds s t
    caps.vmm_2 caps.candidate_vmm_2 caps.vmul_15 caps.candidate_vmul_15
    (related ⟨"vmm_2","candidate_vmm_2",81920⟩ (by decide +kernel))
  have agree42 : ReadsAgree active43 a42 b42 :=
    prepend written42 active42 (by decide +kernel) (by decide +kernel) s t a42 b42
      related result42.sameResult result42.originalFrame result42.candidateFrame
  have frameA42 : FrameOriginal writes43 baseA a42 :=
    prepend_frame_original written42 writes42 baseA s a42 outsideA result42.originalFrame
  have frameB42 : FrameCandidate writes43 baseB b42 :=
    prepend_frame_candidate written42 writes42 baseB t b42 outsideB result42.candidateFrame
  obtain ⟨a43,b43,result43⟩ := pairedStage43 rest bounds a42 b42
    caps.vmm_2 caps.candidate_vmm_2 caps.vmul_16 caps.candidate_vmul_16
    (agree42 ⟨"vmm_2","candidate_vmm_2",81920⟩ (by decide +kernel))
  have agree43 : ReadsAgree active44 a43 b43 :=
    prepend written43 active43 (by decide +kernel) (by decide +kernel) a42 b42 a43 b43
      agree42 result43.sameResult result43.originalFrame result43.candidateFrame
  have frameA43 : FrameOriginal writes44 baseA a43 :=
    prepend_frame_original written43 writes43 baseA a42 a43 frameA42 result43.originalFrame
  have frameB43 : FrameCandidate writes44 baseB b43 :=
    prepend_frame_candidate written43 writes43 baseB b42 b43 frameB42 result43.candidateFrame
  obtain ⟨a44,b44,result44⟩ := pairedStage44 rest bounds a43 b43
    caps.vmul_15 caps.vmul_16 caps.candidate_vmul_15 caps.candidate_vmul_16 caps.vsub_1 caps.candidate_vsub_1
    (agree43 ⟨"vmul_15","candidate_vmul_15",8192⟩ (by decide +kernel))
    (agree43 ⟨"vmul_16","candidate_vmul_16",8192⟩ (by decide +kernel))
  have agree44 : ReadsAgree active45 a44 b44 :=
    prepend written44 active44 (by decide +kernel) (by decide +kernel) a43 b43 a44 b44
      agree43 result44.sameResult result44.originalFrame result44.candidateFrame
  have frameA44 : FrameOriginal writes45 baseA a44 :=
    prepend_frame_original written44 writes44 baseA a43 a44 frameA43 result44.originalFrame
  have frameB44 : FrameCandidate writes45 baseB b44 :=
    prepend_frame_candidate written44 writes44 baseB b43 b44 frameB43 result44.candidateFrame
  obtain ⟨a45,b45,result45⟩ := pairedStage45 rest bounds a44 b44
    caps.vmm_2 caps.candidate_vmm_2 caps.vmul_17 caps.candidate_vmul_17
    (agree44 ⟨"vmm_2","candidate_vmm_2",81920⟩ (by decide +kernel))
  have agree45 : ReadsAgree active46 a45 b45 :=
    prepend written45 active45 (by decide +kernel) (by decide +kernel) a44 b44 a45 b45
      agree44 result45.sameResult result45.originalFrame result45.candidateFrame
  have frameA45 : FrameOriginal writes46 baseA a45 :=
    prepend_frame_original written45 writes45 baseA a44 a45 frameA44 result45.originalFrame
  have frameB45 : FrameCandidate writes46 baseB b45 :=
    prepend_frame_candidate written45 writes45 baseB b44 b45 frameB44 result45.candidateFrame
  obtain ⟨a46,b46,result46⟩ := pairedStage46 rest bounds a45 b45
    caps.vmm_2 caps.candidate_vmm_2 caps.vmul_18 caps.candidate_vmul_18
    (agree45 ⟨"vmm_2","candidate_vmm_2",81920⟩ (by decide +kernel))
  have agree46 : ReadsAgree active47 a46 b46 :=
    prepend written46 active46 (by decide +kernel) (by decide +kernel) a45 b45 a46 b46
      agree45 result46.sameResult result46.originalFrame result46.candidateFrame
  have frameA46 : FrameOriginal writes47 baseA a46 :=
    prepend_frame_original written46 writes46 baseA a45 a46 frameA45 result46.originalFrame
  have frameB46 : FrameCandidate writes47 baseB b46 :=
    prepend_frame_candidate written46 writes46 baseB b45 b46 frameB45 result46.candidateFrame
  obtain ⟨a47,b47,result47⟩ := pairedStage47 rest bounds a46 b46
    caps.vmul_17 caps.vmul_18 caps.candidate_vmul_17 caps.candidate_vmul_18 caps.vadd_5 caps.candidate_vadd_5
    (agree46 ⟨"vmul_17","candidate_vmul_17",8192⟩ (by decide +kernel))
    (agree46 ⟨"vmul_18","candidate_vmul_18",8192⟩ (by decide +kernel))
  have agree47 : ReadsAgree active48 a47 b47 :=
    prepend written47 active47 (by decide +kernel) (by decide +kernel) a46 b46 a47 b47
      agree46 result47.sameResult result47.originalFrame result47.candidateFrame
  have frameA47 : FrameOriginal writes48 baseA a47 :=
    prepend_frame_original written47 writes47 baseA a46 a47 frameA46 result47.originalFrame
  have frameB47 : FrameCandidate writes48 baseB b47 :=
    prepend_frame_candidate written47 writes47 baseB b46 b47 frameB46 result47.candidateFrame
  obtain ⟨a48,b48,result48⟩ := pairedStage48 rest bounds a47 b47
    caps.vsub_1 caps.vadd_5 caps.candidate_vsub_1 caps.candidate_vadd_5 caps.vcat_1 caps.candidate_vcat_1
    (agree47 ⟨"vsub_1","candidate_vsub_1",8192⟩ (by decide +kernel))
    (agree47 ⟨"vadd_5","candidate_vadd_5",8192⟩ (by decide +kernel))
  have agree48 : ReadsAgree active49 a48 b48 :=
    prepend written48 active48 (by decide +kernel) (by decide +kernel) a47 b47 a48 b48
      agree47 result48.sameResult result48.originalFrame result48.candidateFrame
  have frameA48 : FrameOriginal writes49 baseA a48 :=
    prepend_frame_original written48 writes48 baseA a47 a48 frameA47 result48.originalFrame
  have frameB48 : FrameCandidate writes49 baseB b48 :=
    prepend_frame_candidate written48 writes48 baseB b47 b48 frameB47 result48.candidateFrame
  exact ⟨a48,b48,result42.originalTrace.concat (result43.originalTrace.concat (result44.originalTrace.concat (result45.originalTrace.concat (result46.originalTrace.concat (result47.originalTrace.concat (result48.originalTrace)))))),
    result42.candidateTrace.concat (result43.candidateTrace.concat (result44.candidateTrace.concat (result45.candidateTrace.concat (result46.candidateTrace.concat (result47.candidateTrace.concat (result48.candidateTrace)))))),agree48,frameA48,frameB48⟩

#axiomsClean executeBlock42

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
