import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block042
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage049
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage050
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage051
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage052
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage053
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage054
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage055

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active50 := written49 :: active49
def writes50 := written49 :: writes49
def active51 := written50 :: active50
def writes51 := written50 :: writes50
def active52 := written51 :: active51
def writes52 := written51 :: writes51
def active53 := written52 :: active52
def writes53 := written52 :: writes52
def active54 := written53 :: active53
def writes54 := written53 :: writes53
def active55 := written54 :: active54
def writes55 := written54 :: writes54
def active56 := written55 :: active55
def writes56 := written55 :: writes55

theorem executeBlock49 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active49 s t)
    (outsideA : FrameOriginal writes49 baseA s) (outsideB : FrameCandidate writes49 baseB t) :
    ∃ a b, Trace (model rest) bounds (original49.surfaceBody ++ original50.surfaceBody ++ original51.surfaceBody ++ original52.surfaceBody ++ original53.surfaceBody ++ original54.surfaceBody ++ original55.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate49.surfaceBody ++ candidate50.surfaceBody ++ candidate51.surfaceBody ++ candidate52.surfaceBody ++ candidate53.surfaceBody ++ candidate54.surfaceBody ++ candidate55.surfaceBody) t b ∧
      ReadsAgree active56 a b ∧ FrameOriginal writes56 baseA a ∧ FrameCandidate writes56 baseB b := by
  obtain ⟨a49,b49,result49⟩ := pairedStage49 rest bounds s t
    caps.vto_copy_20 caps.vto_copy_5 caps.candidate_vto_copy_20 caps.candidate_vto_copy_5 caps.vbmm caps.candidate_vbmm
    (related ⟨"vto_copy_20","candidate_vto_copy_20",65536⟩ (by decide +kernel))
    (related ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree49 : ReadsAgree active50 a49 b49 :=
    prepend written49 active49 (by decide +kernel) (by decide +kernel) s t a49 b49
      related result49.sameResult result49.originalFrame result49.candidateFrame
  have frameA49 : FrameOriginal writes50 baseA a49 :=
    prepend_frame_original written49 writes49 baseA s a49 outsideA result49.originalFrame
  have frameB49 : FrameCandidate writes50 baseB b49 :=
    prepend_frame_candidate written49 writes49 baseB t b49 outsideB result49.candidateFrame
  obtain ⟨a50,b50,result50⟩ := pairedStage50 rest bounds a49 b49
    caps.vto_copy_20 caps.vto_copy_5 caps.candidate_vto_copy_20 caps.candidate_vto_copy_5 caps.vbmm_1 caps.candidate_vbmm_1
    (agree49 ⟨"vto_copy_20","candidate_vto_copy_20",65536⟩ (by decide +kernel))
    (agree49 ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩ (by decide +kernel))
  have agree50 : ReadsAgree active51 a50 b50 :=
    prepend written50 active50 (by decide +kernel) (by decide +kernel) a49 b49 a50 b50
      agree49 result50.sameResult result50.originalFrame result50.candidateFrame
  have frameA50 : FrameOriginal writes51 baseA a50 :=
    prepend_frame_original written50 writes50 baseA a49 a50 frameA49 result50.originalFrame
  have frameB50 : FrameCandidate writes51 baseB b50 :=
    prepend_frame_candidate written50 writes50 baseB b49 b50 frameB49 result50.candidateFrame
  obtain ⟨a51,b51,result51⟩ := pairedStage51 rest bounds a50 b50
    caps.vmm_1 caps.vcat caps.candidate_vmm_1 caps.candidate_vcat caps.vcat_2 caps.candidate_vcat_2
    (agree50 ⟨"vmm_1","candidate_vmm_1",393216⟩ (by decide +kernel))
    (agree50 ⟨"vcat","candidate_vcat",131072⟩ (by decide +kernel))
  have agree51 : ReadsAgree active52 a51 b51 :=
    prepend written51 active51 (by decide +kernel) (by decide +kernel) a50 b50 a51 b51
      agree50 result51.sameResult result51.originalFrame result51.candidateFrame
  have frameA51 : FrameOriginal writes52 baseA a51 :=
    prepend_frame_original written51 writes51 baseA a50 a51 frameA50 result51.originalFrame
  have frameB51 : FrameCandidate writes52 baseB b51 :=
    prepend_frame_candidate written51 writes51 baseB b50 b51 frameB50 result51.candidateFrame
  obtain ⟨a52,b52,result52⟩ := pairedStage52 rest bounds a51 b51
    caps.vbmm caps.vcat_1 caps.candidate_vbmm caps.candidate_vcat_1 caps.vcat_3 caps.candidate_vcat_3
    (agree51 ⟨"vbmm","candidate_vbmm",262144⟩ (by decide +kernel))
    (agree51 ⟨"vcat_1","candidate_vcat_1",16384⟩ (by decide +kernel))
  have agree52 : ReadsAgree active53 a52 b52 :=
    prepend written52 active52 (by decide +kernel) (by decide +kernel) a51 b51 a52 b52
      agree51 result52.sameResult result52.originalFrame result52.candidateFrame
  have frameA52 : FrameOriginal writes53 baseA a52 :=
    prepend_frame_original written52 writes52 baseA a51 a52 frameA51 result52.originalFrame
  have frameB52 : FrameCandidate writes53 baseB b52 :=
    prepend_frame_candidate written52 writes52 baseB b51 b52 frameB51 result52.candidateFrame
  obtain ⟨a53,b53,result53⟩ := pairedStage53 rest bounds a52 b52
    caps.vcat_2 caps.candidate_vcat_2 caps.vto_copy_21 caps.candidate_vto_copy_21
    (agree52 ⟨"vcat_2","candidate_vcat_2",393216⟩ (by decide +kernel))
  have agree53 : ReadsAgree active54 a53 b53 :=
    prepend written53 active53 (by decide +kernel) (by decide +kernel) a52 b52 a53 b53
      agree52 result53.sameResult result53.originalFrame result53.candidateFrame
  have frameA53 : FrameOriginal writes54 baseA a53 :=
    prepend_frame_original written53 writes53 baseA a52 a53 frameA52 result53.originalFrame
  have frameB53 : FrameCandidate writes54 baseB b53 :=
    prepend_frame_candidate written53 writes53 baseB b52 b53 frameB52 result53.candidateFrame
  obtain ⟨a54,b54,result54⟩ := pairedStage54 rest bounds a53 b53
    caps.vcat_3 caps.candidate_vcat_3 caps.vto_copy_22 caps.candidate_vto_copy_22
    (agree53 ⟨"vcat_3","candidate_vcat_3",393216⟩ (by decide +kernel))
  have agree54 : ReadsAgree active55 a54 b54 :=
    prepend written54 active54 (by decide +kernel) (by decide +kernel) a53 b53 a54 b54
      agree53 result54.sameResult result54.originalFrame result54.candidateFrame
  have frameA54 : FrameOriginal writes55 baseA a54 :=
    prepend_frame_original written54 writes54 baseA a53 a54 frameA53 result54.originalFrame
  have frameB54 : FrameCandidate writes55 baseB b54 :=
    prepend_frame_candidate written54 writes54 baseB b53 b54 frameB53 result54.candidateFrame
  obtain ⟨a55,b55,result55⟩ := pairedStage55 rest bounds a54 b54
    caps.vto_copy_21 caps.vto_copy_22 caps.candidate_vto_copy_21 caps.candidate_vto_copy_22 caps.vbmm_2 caps.candidate_vbmm_2
    (agree54 ⟨"vto_copy_21","candidate_vto_copy_21",196608⟩ (by decide +kernel))
    (agree54 ⟨"vto_copy_22","candidate_vto_copy_22",196608⟩ (by decide +kernel))
  have agree55 : ReadsAgree active56 a55 b55 :=
    prepend written55 active55 (by decide +kernel) (by decide +kernel) a54 b54 a55 b55
      agree54 result55.sameResult result55.originalFrame result55.candidateFrame
  have frameA55 : FrameOriginal writes56 baseA a55 :=
    prepend_frame_original written55 writes55 baseA a54 a55 frameA54 result55.originalFrame
  have frameB55 : FrameCandidate writes56 baseB b55 :=
    prepend_frame_candidate written55 writes55 baseB b54 b55 frameB54 result55.candidateFrame
  exact ⟨a55,b55,result49.originalTrace.concat (result50.originalTrace.concat (result51.originalTrace.concat (result52.originalTrace.concat (result53.originalTrace.concat (result54.originalTrace.concat (result55.originalTrace)))))),
    result49.candidateTrace.concat (result50.candidateTrace.concat (result51.candidateTrace.concat (result52.candidateTrace.concat (result53.candidateTrace.concat (result54.candidateTrace.concat (result55.candidateTrace)))))),agree55,frameA55,frameB55⟩

#axiomsClean executeBlock49

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
