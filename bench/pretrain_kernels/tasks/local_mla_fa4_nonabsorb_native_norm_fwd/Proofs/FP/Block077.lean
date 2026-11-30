import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Block070
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage077

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active78 := written77 :: active77
def writes78 := written77 :: writes77

theorem executeBlock77 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active77 s t)
    (outsideA : FrameOriginal writes77 baseA s) (outsideB : FrameCandidate writes77 baseB t) :
    ∃ a b, Trace (model rest) bounds (original77.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate77.surfaceBody) t b ∧
      ReadsAgree active78 a b ∧ FrameOriginal writes78 baseA a ∧ FrameCandidate writes78 baseB b := by
  obtain ⟨a77,b77,result77⟩ := pairedStage77 rest bounds s t
    caps.vmm_3 caps.candidate_vmm_3 caps.out
    (related ⟨"vmm_3","candidate_vmm_3",131072⟩ (by decide +kernel))
  have agree77 : ReadsAgree active78 a77 b77 :=
    prepend written77 active77 (by decide +kernel) (by decide +kernel) s t a77 b77
      related result77.sameResult result77.originalFrame result77.candidateFrame
  have frameA77 : FrameOriginal writes78 baseA a77 :=
    prepend_frame_original written77 writes77 baseA s a77 outsideA result77.originalFrame
  have frameB77 : FrameCandidate writes78 baseB b77 :=
    prepend_frame_candidate written77 writes77 baseB t b77 outsideB result77.candidateFrame
  exact ⟨a77,b77,result77.originalTrace,
    result77.candidateTrace,agree77,frameA77,frameB77⟩

#axiomsClean executeBlock77

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
