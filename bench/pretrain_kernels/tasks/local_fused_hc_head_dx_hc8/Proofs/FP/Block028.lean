import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Block021
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage028
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage029
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage030
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Stage031

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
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

theorem executeBlock28 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active28 s t)
    (outsideA : FrameOriginal writes28 baseA s) (outsideB : FrameCandidate writes28 baseB t) :
    ∃ a b, Trace (model rest) bounds (original28.surfaceBody ++ original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody) t b ∧
      ReadsAgree active32 a b ∧ FrameOriginal writes32 baseA a ∧ FrameCandidate writes32 baseB b := by
  obtain ⟨a28,b28,result28⟩ := pairedStage28 rest bounds s t
    caps.vdiv caps.vmul_10 caps.candidate_vdiv caps.candidate_vmul_10 caps.vmul_11 caps.candidate_vmul_11
    (related ⟨"vdiv","candidate_vdiv",134217728⟩ (by decide +kernel))
    (related ⟨"vmul_10","candidate_vmul_10",134217728⟩ (by decide +kernel))
  have agree28 : ReadsAgree active29 a28 b28 :=
    prepend written28 active28 (by decide +kernel) (by decide +kernel) s t a28 b28
      related result28.sameResult result28.originalFrame result28.candidateFrame
  have frameA28 : FrameOriginal writes29 baseA a28 :=
    prepend_frame_original written28 writes28 baseA s a28 outsideA result28.originalFrame
  have frameB28 : FrameCandidate writes29 baseB b28 :=
    prepend_frame_candidate written28 writes28 baseB t b28 outsideB result28.candidateFrame
  obtain ⟨a29,b29,result29⟩ := pairedStage29 rest bounds a28 b28
    caps.vadd_3 caps.vmul_11 caps.candidate_vadd_3 caps.candidate_vmul_11 caps.vadd_4 caps.candidate_vadd_4
    (agree28 ⟨"vadd_3","candidate_vadd_3",134217728⟩ (by decide +kernel))
    (agree28 ⟨"vmul_11","candidate_vmul_11",134217728⟩ (by decide +kernel))
  have agree29 : ReadsAgree active30 a29 b29 :=
    prepend written29 active29 (by decide +kernel) (by decide +kernel) a28 b28 a29 b29
      agree28 result29.sameResult result29.originalFrame result29.candidateFrame
  have frameA29 : FrameOriginal writes30 baseA a29 :=
    prepend_frame_original written29 writes29 baseA a28 a29 frameA28 result29.originalFrame
  have frameB29 : FrameCandidate writes30 baseB b29 :=
    prepend_frame_candidate written29 writes29 baseB b28 b29 frameB28 result29.candidateFrame
  obtain ⟨a30,b30,result30⟩ := pairedStage30 rest bounds a29 b29
    caps.vadd_4 caps.candidate_vadd_4 caps.vto_copy_3 caps.candidate_vto_copy_3
    (agree29 ⟨"vadd_4","candidate_vadd_4",134217728⟩ (by decide +kernel))
  have agree30 : ReadsAgree active31 a30 b30 :=
    prepend written30 active30 (by decide +kernel) (by decide +kernel) a29 b29 a30 b30
      agree29 result30.sameResult result30.originalFrame result30.candidateFrame
  have frameA30 : FrameOriginal writes31 baseA a30 :=
    prepend_frame_original written30 writes30 baseA a29 a30 frameA29 result30.originalFrame
  have frameB30 : FrameCandidate writes31 baseB b30 :=
    prepend_frame_candidate written30 writes30 baseB b29 b30 frameB29 result30.candidateFrame
  obtain ⟨a31,b31,result31⟩ := pairedStage31 rest bounds a30 b30
    caps.vto_copy_3 caps.candidate_vto_copy_3 caps.out
    (agree30 ⟨"vto_copy_3","candidate_vto_copy_3",134217728⟩ (by decide +kernel))
  have agree31 : ReadsAgree active32 a31 b31 :=
    prepend written31 active31 (by decide +kernel) (by decide +kernel) a30 b30 a31 b31
      agree30 result31.sameResult result31.originalFrame result31.candidateFrame
  have frameA31 : FrameOriginal writes32 baseA a31 :=
    prepend_frame_original written31 writes31 baseA a30 a31 frameA30 result31.originalFrame
  have frameB31 : FrameCandidate writes32 baseB b31 :=
    prepend_frame_candidate written31 writes31 baseB b30 b31 frameB30 result31.candidateFrame
  exact ⟨a31,b31,result28.originalTrace.concat (result29.originalTrace.concat (result30.originalTrace.concat (result31.originalTrace))),
    result28.candidateTrace.concat (result29.candidateTrace.concat (result30.candidateTrace.concat (result31.candidateTrace))),agree31,frameA31,frameB31⟩

#axiomsClean executeBlock28

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
