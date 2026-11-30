import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseBlock00
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePair07
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePair08

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

def active8 := written7 :: active7
def writes8 := written7 :: writes7
def active9 := written8 :: active8
def writes9 := written8 :: writes8

theorem executeBlock7 (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active7 s t)
    (outsideA : FrameOriginal writes7 baseA s) (outsideB : FrameCandidate writes7 baseB t) :
    ∃ a b, Trace (model rest) bounds (original7.surfaceBody ++ original8.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate7.surfaceBody ++ candidate8.surfaceBody) t b ∧
      ReadsAgree active9 a b ∧ FrameOriginal writes9 baseA a ∧ FrameCandidate writes9 baseB b := by
  obtain ⟨a7,b7,result7⟩ := pairedStage7 rest bounds s t
    caps.vdiv caps.candidate_vdiv caps.visnan caps.candidate_visnan
    (related ⟨"vdiv","candidate_vdiv",512⟩ (by decide +kernel))
  have agree7 : ReadsAgree active8 a7 b7 :=
    prepend written7 active7 (by decide +kernel) (by decide +kernel) s t a7 b7
      related result7.sameResult result7.originalFrame result7.candidateFrame
  have frameA7 : FrameOriginal writes8 baseA a7 :=
    prepend_frame_original written7 writes7 baseA s a7 outsideA result7.originalFrame
  have frameB7 : FrameCandidate writes8 baseB b7 :=
    prepend_frame_candidate written7 writes7 baseB t b7 outsideB result7.candidateFrame
  obtain ⟨a8,b8,result8⟩ := pairedStage8 rest bounds a7 b7
    caps.visnan caps.literal_nan caps.vdiv caps.candidate_visnan caps.candidate_literal_nan caps.candidate_vdiv caps.vwhere caps.candidate_vwhere
    (agree7 ⟨"visnan","candidate_visnan",512⟩ (by decide +kernel))
    (agree7 ⟨"literal_nan","candidate_literal_nan",1⟩ (by decide +kernel))
    (agree7 ⟨"vdiv","candidate_vdiv",512⟩ (by decide +kernel))
  have agree8 : ReadsAgree active9 a8 b8 :=
    prepend written8 active8 (by decide +kernel) (by decide +kernel) a7 b7 a8 b8
      agree7 result8.sameResult result8.originalFrame result8.candidateFrame
  have frameA8 : FrameOriginal writes9 baseA a8 :=
    prepend_frame_original written8 writes8 baseA a7 a8 frameA7 result8.originalFrame
  have frameB8 : FrameCandidate writes9 baseB b8 :=
    prepend_frame_candidate written8 writes8 baseB b7 b8 frameB7 result8.candidateFrame
  refine ⟨a8,b8,?_,?_,agree8,frameA8,frameB8⟩
  · simpa only [List.append_assoc] using result7.originalTrace.concat (result8.originalTrace)
  · simpa only [List.append_assoc] using result7.candidateTrace.concat (result8.candidateTrace)

#axiomsClean executeBlock7

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
