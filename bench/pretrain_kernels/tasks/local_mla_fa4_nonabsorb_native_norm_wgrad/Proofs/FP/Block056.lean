import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Block049
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage056
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage057
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage058
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage059
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage060
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage061
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Stage062

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active57 := written56 :: active56
def writes57 := written56 :: writes56
def active58 := written57 :: active57
def writes58 := written57 :: writes57
def active59 := written58 :: active58
def writes59 := written58 :: writes58
def active60 := written59 :: active59
def writes60 := written59 :: writes59
def active61 := written60 :: active60
def writes61 := written60 :: writes60
def active62 := written61 :: active61
def writes62 := written61 :: writes61
def active63 := written62 :: active62
def writes63 := written62 :: writes62

theorem executeBlock56 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active56 s t)
    (outsideA : FrameOriginal writes56 baseA s) (outsideB : FrameCandidate writes56 baseB t) :
    ∃ a b, Trace (model rest) bounds (original56.surfaceBody ++ original57.surfaceBody ++ original58.surfaceBody ++ original59.surfaceBody ++ original60.surfaceBody ++ original61.surfaceBody ++ original62.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate56.surfaceBody ++ candidate57.surfaceBody ++ candidate58.surfaceBody ++ candidate59.surfaceBody ++ candidate60.surfaceBody ++ candidate61.surfaceBody ++ candidate62.surfaceBody) t b ∧
      ReadsAgree active63 a b ∧ FrameOriginal writes63 baseA a ∧ FrameCandidate writes63 baseB b := by
  obtain ⟨a56,b56,result56⟩ := pairedStage56 rest bounds s t
    caps.vbmm_2 caps.candidate_vbmm_2 caps.vmul_19 caps.candidate_vmul_19
    (related ⟨"vbmm_2","candidate_vbmm_2",131072⟩ (by decide +kernel))
  have agree56 : ReadsAgree active57 a56 b56 :=
    prepend written56 active56 (by decide +kernel) (by decide +kernel) s t a56 b56
      related result56.sameResult result56.originalFrame result56.candidateFrame
  have frameA56 : FrameOriginal writes57 baseA a56 :=
    prepend_frame_original written56 writes56 baseA s a56 outsideA result56.originalFrame
  have frameB56 : FrameCandidate writes57 baseB b56 :=
    prepend_frame_candidate written56 writes56 baseB t b56 outsideB result56.candidateFrame
  obtain ⟨a57,b57,result57⟩ := pairedStage57 rest bounds a56 b56
    caps.vadd_6 caps.candidate_vadd_6
  have agree57 : ReadsAgree active58 a57 b57 :=
    prepend written57 active57 (by decide +kernel) (by decide +kernel) a56 b56 a57 b57
      agree56 result57.sameResult result57.originalFrame result57.candidateFrame
  have frameA57 : FrameOriginal writes58 baseA a57 :=
    prepend_frame_original written57 writes57 baseA a56 a57 frameA56 result57.originalFrame
  have frameB57 : FrameCandidate writes58 baseB b57 :=
    prepend_frame_candidate written57 writes57 baseB b56 b57 frameB56 result57.candidateFrame
  obtain ⟨a58,b58,result58⟩ := pairedStage58 rest bounds a57 b57
    caps.vadd_6 caps.candidate_vadd_6 caps.vsub_2 caps.candidate_vsub_2
    (agree57 ⟨"vadd_6","candidate_vadd_6",128⟩ (by decide +kernel))
  have agree58 : ReadsAgree active59 a58 b58 :=
    prepend written58 active58 (by decide +kernel) (by decide +kernel) a57 b57 a58 b58
      agree57 result58.sameResult result58.originalFrame result58.candidateFrame
  have frameA58 : FrameOriginal writes59 baseA a58 :=
    prepend_frame_original written58 writes58 baseA a57 a58 frameA57 result58.originalFrame
  have frameB58 : FrameCandidate writes59 baseB b58 :=
    prepend_frame_candidate written58 writes58 baseB b57 b58 frameB57 result58.candidateFrame
  obtain ⟨a59,b59,result59⟩ := pairedStage59 rest bounds a58 b58
    caps.vsub_2 caps.candidate_vsub_2 caps.vgt caps.candidate_vgt
    (agree58 ⟨"vsub_2","candidate_vsub_2",128⟩ (by decide +kernel))
  have agree59 : ReadsAgree active60 a59 b59 :=
    prepend written59 active59 (by decide +kernel) (by decide +kernel) a58 b58 a59 b59
      agree58 result59.sameResult result59.originalFrame result59.candidateFrame
  have frameA59 : FrameOriginal writes60 baseA a59 :=
    prepend_frame_original written59 writes59 baseA a58 a59 frameA58 result59.originalFrame
  have frameB59 : FrameCandidate writes60 baseB b59 :=
    prepend_frame_candidate written59 writes59 baseB b58 b59 frameB58 result59.candidateFrame
  obtain ⟨a60,b60,result60⟩ := pairedStage60 rest bounds a59 b59
    caps.vgt caps.vmul_19 caps.candidate_vgt caps.candidate_vmul_19 caps.vmasked_fill_2 caps.candidate_vmasked_fill_2
    (agree59 ⟨"vgt","candidate_vgt",16384⟩ (by decide +kernel))
    (agree59 ⟨"vmul_19","candidate_vmul_19",131072⟩ (by decide +kernel))
  have agree60 : ReadsAgree active61 a60 b60 :=
    prepend written60 active60 (by decide +kernel) (by decide +kernel) a59 b59 a60 b60
      agree59 result60.sameResult result60.originalFrame result60.candidateFrame
  have frameA60 : FrameOriginal writes61 baseA a60 :=
    prepend_frame_original written60 writes60 baseA a59 a60 frameA59 result60.originalFrame
  have frameB60 : FrameCandidate writes61 baseB b60 :=
    prepend_frame_candidate written60 writes60 baseB b59 b60 frameB59 result60.candidateFrame
  obtain ⟨a61,b61,result61⟩ := pairedStage61 rest bounds a60 b60
    caps.vmasked_fill_2 caps.candidate_vmasked_fill_2 caps.vsoftmax caps.candidate_vsoftmax
    (agree60 ⟨"vmasked_fill_2","candidate_vmasked_fill_2",131072⟩ (by decide +kernel))
  have agree61 : ReadsAgree active62 a61 b61 :=
    prepend written61 active61 (by decide +kernel) (by decide +kernel) a60 b60 a61 b61
      agree60 result61.sameResult result61.originalFrame result61.candidateFrame
  have frameA61 : FrameOriginal writes62 baseA a61 :=
    prepend_frame_original written61 writes61 baseA a60 a61 frameA60 result61.originalFrame
  have frameB61 : FrameCandidate writes62 baseB b61 :=
    prepend_frame_candidate written61 writes61 baseB b60 b61 frameB60 result61.candidateFrame
  obtain ⟨a62,b62,result62⟩ := pairedStage62 rest bounds a61 b61
    caps.vsoftmax caps.candidate_vsoftmax caps.vto_copy_23 caps.candidate_vto_copy_23
    (agree61 ⟨"vsoftmax","candidate_vsoftmax",131072⟩ (by decide +kernel))
  have agree62 : ReadsAgree active63 a62 b62 :=
    prepend written62 active62 (by decide +kernel) (by decide +kernel) a61 b61 a62 b62
      agree61 result62.sameResult result62.originalFrame result62.candidateFrame
  have frameA62 : FrameOriginal writes63 baseA a62 :=
    prepend_frame_original written62 writes62 baseA a61 a62 frameA61 result62.originalFrame
  have frameB62 : FrameCandidate writes63 baseB b62 :=
    prepend_frame_candidate written62 writes62 baseB b61 b62 frameB61 result62.candidateFrame
  exact ⟨a62,b62,result56.originalTrace.concat (result57.originalTrace.concat (result58.originalTrace.concat (result59.originalTrace.concat (result60.originalTrace.concat (result61.originalTrace.concat (result62.originalTrace)))))),
    result56.candidateTrace.concat (result57.candidateTrace.concat (result58.candidateTrace.concat (result59.candidateTrace.concat (result60.candidateTrace.concat (result61.candidateTrace.concat (result62.candidateTrace)))))),agree62,frameA62,frameB62⟩

#axiomsClean executeBlock56

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
