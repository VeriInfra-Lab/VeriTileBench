import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block021
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage028
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage029
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage030
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage031
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage032
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage033
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage034

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active29 := written28 :: active28
def writes29 := written28 :: writes28
def active30 := written29 :: active29
def writes30 := written29 :: writes29
def active31 := written30 :: active30
def writes31 := written30 :: writes30
def active32 := written31 :: active31
def writes32 := written31 :: writes31
def active33 := written32 :: active32
def writes33 := written32 :: writes32
def active34 := written33 :: active33
def writes34 := written33 :: writes33
def active35 := written34 :: active34
def writes35 := written34 :: writes34

theorem executeBlock28 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active28 s t)
    (outsideA : FrameOriginal writes28 baseA s) (outsideB : FrameCandidate writes28 baseB t) :
    ∃ a b, Trace (model rest) bounds (original28.surfaceBody ++ original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++ original33.surfaceBody ++ original34.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody) t b ∧
      ReadsAgree active35 a b ∧ FrameOriginal writes35 baseA a ∧ FrameCandidate writes35 baseB b := by
  obtain ⟨a28,b28,result28⟩ := pairedStage28 rest bounds s t
    caps.vto_copy_19 caps.candidate_vto_copy_19 caps.vpow_2 caps.candidate_vpow_2
    (related ⟨"vto_copy_19","candidate_vto_copy_19",65536⟩ (by decide +kernel))
  have agree28 : ReadsAgree active29 a28 b28 :=
    prepend written28 active28 (by decide +kernel) (by decide +kernel) s t a28 b28
      related result28.sameResult result28.originalFrame result28.candidateFrame
  have frameA28 : FrameOriginal writes29 baseA a28 :=
    prepend_frame_original written28 writes28 baseA s a28 outsideA result28.originalFrame
  have frameB28 : FrameCandidate writes29 baseB b28 :=
    prepend_frame_candidate written28 writes28 baseB t b28 outsideB result28.candidateFrame
  obtain ⟨a29,b29,result29⟩ := pairedStage29 rest bounds a28 b28
    caps.vpow_2 caps.candidate_vpow_2 caps.vmean_1 caps.candidate_vmean_1
    (agree28 ⟨"vpow_2","candidate_vpow_2",65536⟩ (by decide +kernel))
  have agree29 : ReadsAgree active30 a29 b29 :=
    prepend written29 active29 (by decide +kernel) (by decide +kernel) a28 b28 a29 b29
      agree28 result29.sameResult result29.originalFrame result29.candidateFrame
  have frameA29 : FrameOriginal writes30 baseA a29 :=
    prepend_frame_original written29 writes29 baseA a28 a29 frameA28 result29.originalFrame
  have frameB29 : FrameCandidate writes30 baseB b29 :=
    prepend_frame_candidate written29 writes29 baseB b28 b29 frameB28 result29.candidateFrame
  obtain ⟨a30,b30,result30⟩ := pairedStage30 rest bounds a29 b29
    caps.vmean_1 caps.candidate_vmean_1 caps.vadd_3 caps.candidate_vadd_3
    (agree29 ⟨"vmean_1","candidate_vmean_1",256⟩ (by decide +kernel))
  have agree30 : ReadsAgree active31 a30 b30 :=
    prepend written30 active30 (by decide +kernel) (by decide +kernel) a29 b29 a30 b30
      agree29 result30.sameResult result30.originalFrame result30.candidateFrame
  have frameA30 : FrameOriginal writes31 baseA a30 :=
    prepend_frame_original written30 writes30 baseA a29 a30 frameA29 result30.originalFrame
  have frameB30 : FrameCandidate writes31 baseB b30 :=
    prepend_frame_candidate written30 writes30 baseB b29 b30 frameB29 result30.candidateFrame
  obtain ⟨a31,b31,result31⟩ := pairedStage31 rest bounds a30 b30
    caps.vadd_3 caps.candidate_vadd_3 caps.vrsqrt_1 caps.candidate_vrsqrt_1
    (agree30 ⟨"vadd_3","candidate_vadd_3",256⟩ (by decide +kernel))
  have agree31 : ReadsAgree active32 a31 b31 :=
    prepend written31 active31 (by decide +kernel) (by decide +kernel) a30 b30 a31 b31
      agree30 result31.sameResult result31.originalFrame result31.candidateFrame
  have frameA31 : FrameOriginal writes32 baseA a31 :=
    prepend_frame_original written31 writes31 baseA a30 a31 frameA30 result31.originalFrame
  have frameB31 : FrameCandidate writes32 baseB b31 :=
    prepend_frame_candidate written31 writes31 baseB b30 b31 frameB30 result31.candidateFrame
  obtain ⟨a32,b32,result32⟩ := pairedStage32 rest bounds a31 b31
    caps.vto_copy_19 caps.vrsqrt_1 caps.candidate_vto_copy_19 caps.candidate_vrsqrt_1 caps.vmul_9 caps.candidate_vmul_9
    (agree31 ⟨"vto_copy_19","candidate_vto_copy_19",65536⟩ (by decide +kernel))
    (agree31 ⟨"vrsqrt_1","candidate_vrsqrt_1",256⟩ (by decide +kernel))
  have agree32 : ReadsAgree active33 a32 b32 :=
    prepend written32 active32 (by decide +kernel) (by decide +kernel) a31 b31 a32 b32
      agree31 result32.sameResult result32.originalFrame result32.candidateFrame
  have frameA32 : FrameOriginal writes33 baseA a32 :=
    prepend_frame_original written32 writes32 baseA a31 a32 frameA31 result32.originalFrame
  have frameB32 : FrameCandidate writes33 baseB b32 :=
    prepend_frame_candidate written32 writes32 baseB b31 b32 frameB31 result32.candidateFrame
  obtain ⟨a33,b33,result33⟩ := pairedStage33 rest bounds a32 b32
    caps.vto_copy_16 caps.vmul_9 caps.candidate_vmul_9 caps.candidate_vto_copy_16 caps.vmul_10 caps.candidate_vmul_10
    (agree32 ⟨"vto_copy_16","candidate_vto_copy_16",256⟩ (by decide +kernel))
    (agree32 ⟨"vmul_9","candidate_vmul_9",65536⟩ (by decide +kernel))
  have agree33 : ReadsAgree active34 a33 b33 :=
    prepend written33 active33 (by decide +kernel) (by decide +kernel) a32 b32 a33 b33
      agree32 result33.sameResult result33.originalFrame result33.candidateFrame
  have frameA33 : FrameOriginal writes34 baseA a33 :=
    prepend_frame_original written33 writes33 baseA a32 a33 frameA32 result33.originalFrame
  have frameB33 : FrameCandidate writes34 baseB b33 :=
    prepend_frame_candidate written33 writes33 baseB b32 b33 frameB32 result33.candidateFrame
  obtain ⟨a34,b34,result34⟩ := pairedStage34 rest bounds a33 b33
    caps.vmul_10 caps.candidate_vmul_10 caps.vto_copy_20 caps.candidate_vto_copy_20
    (agree33 ⟨"vmul_10","candidate_vmul_10",65536⟩ (by decide +kernel))
  have agree34 : ReadsAgree active35 a34 b34 :=
    prepend written34 active34 (by decide +kernel) (by decide +kernel) a33 b33 a34 b34
      agree33 result34.sameResult result34.originalFrame result34.candidateFrame
  have frameA34 : FrameOriginal writes35 baseA a34 :=
    prepend_frame_original written34 writes34 baseA a33 a34 frameA33 result34.originalFrame
  have frameB34 : FrameCandidate writes35 baseB b34 :=
    prepend_frame_candidate written34 writes34 baseB b33 b34 frameB33 result34.candidateFrame
  exact ⟨a34,b34,result28.originalTrace.concat (result29.originalTrace.concat (result30.originalTrace.concat (result31.originalTrace.concat (result32.originalTrace.concat (result33.originalTrace.concat (result34.originalTrace)))))),
    result28.candidateTrace.concat (result29.candidateTrace.concat (result30.candidateTrace.concat (result31.candidateTrace.concat (result32.candidateTrace.concat (result33.candidateTrace.concat (result34.candidateTrace)))))),agree34,frameA34,frameB34⟩

#axiomsClean executeBlock28

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
