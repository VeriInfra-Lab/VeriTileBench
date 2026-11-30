import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block154
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage161
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage162

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active162 := written161 :: active161
def writes162 := written161 :: writes161
def active163 := written162 :: active162
def writes163 := written162 :: writes162

theorem executeBlock161 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active161 s t)
    (outsideA : FrameOriginal writes161 baseA s) (outsideB : FrameCandidate writes161 baseB t) :
    ∃ a b, Trace (model rest) bounds (original161.surfaceBody ++ original162.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate161.surfaceBody ++ candidate162.surfaceBody) t b ∧
      ReadsAgree active163 a b ∧ FrameOriginal writes163 baseA a ∧ FrameCandidate writes163 baseB b := by
  obtain ⟨a161,b161,result161⟩ := pairedStage161 rest bounds s t
    caps.vmm_5 caps.vmm_7 caps.candidate_vmm_5 caps.candidate_vmm_7 caps.vadd_20 caps.candidate_vadd_20
    (related ⟨"vmm_5","candidate_vmm_5",131072⟩ (by decide +kernel))
    (related ⟨"vmm_7","candidate_vmm_7",131072⟩ (by decide +kernel))
  have agree161 : ReadsAgree active162 a161 b161 :=
    prepend written161 active161 (by decide +kernel) (by decide +kernel) s t a161 b161
      related result161.sameResult result161.originalFrame result161.candidateFrame
  have frameA161 : FrameOriginal writes162 baseA a161 :=
    prepend_frame_original written161 writes161 baseA s a161 outsideA result161.originalFrame
  have frameB161 : FrameCandidate writes162 baseB b161 :=
    prepend_frame_candidate written161 writes161 baseB t b161 outsideB result161.candidateFrame
  obtain ⟨a162,b162,result162⟩ := pairedStage162 rest bounds a161 b161
    caps.vadd_20 caps.candidate_vadd_20 caps.out
    (agree161 ⟨"vadd_20","candidate_vadd_20",131072⟩ (by decide +kernel))
  have agree162 : ReadsAgree active163 a162 b162 :=
    prepend written162 active162 (by decide +kernel) (by decide +kernel) a161 b161 a162 b162
      agree161 result162.sameResult result162.originalFrame result162.candidateFrame
  have frameA162 : FrameOriginal writes163 baseA a162 :=
    prepend_frame_original written162 writes162 baseA a161 a162 frameA161 result162.originalFrame
  have frameB162 : FrameCandidate writes163 baseB b162 :=
    prepend_frame_candidate written162 writes162 baseB b161 b162 frameB161 result162.candidateFrame
  exact ⟨a162,b162,result161.originalTrace.concat (result162.originalTrace),
    result161.candidateTrace.concat (result162.candidateTrace),agree162,frameA162,frameB162⟩

#axiomsClean executeBlock161

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
