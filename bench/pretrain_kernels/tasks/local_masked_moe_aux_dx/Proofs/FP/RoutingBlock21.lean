import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RemainingCapacity
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.JoinedNormalization
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest21
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest22
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest23
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest24
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest25
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest26
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest27

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

def active22 := written21 :: active21
def writes22 := written21 :: writes21
def active23 := written22 :: active22
def writes23 := written22 :: writes22
def active24 := written23 :: active23
def writes24 := written23 :: writes23
def active25 := written24 :: active24
def writes25 := written24 :: writes24
def active26 := written25 :: active25
def writes26 := written25 :: writes25
def active27 := written26 :: active26
def writes27 := written26 :: writes26
def active28 := written27 :: active27
def writes28 := written27 :: writes27

theorem runBlock21 (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active21 s t)
    (outsideA : FrameOriginal writes21 baseA s) (outsideB : FrameCandidate writes21 baseB t) :
    ∃ a b, Trace (model rest) bounds (original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody) t b ∧
      ReadsAgree active28 a b ∧ FrameOriginal writes28 baseA a ∧ FrameCandidate writes28 baseB b := by
  obtain ⟨a21, b21, step21⟩ := pairedStage21 rest bounds s t c.vmul c.candidate_vmul_1 c.vsum_4 c.candidate_vsum_5
    (related ⟨"vmul", "candidate_vmul_1", 512⟩ (by decide +kernel))
  have agree21 : ReadsAgree active22 a21 b21 :=
    prepend written21 active21 (by decide +kernel) (by decide +kernel) s t a21 b21
      related step21.sameResult step21.originalFrame step21.candidateFrame
  have frameA21 : FrameOriginal writes22 baseA a21 :=
    prepend_frame_original written21 writes21 baseA s a21 outsideA step21.originalFrame
  have frameB21 : FrameCandidate writes22 baseB b21 :=
    prepend_frame_candidate written21 writes21 baseB t b21 outsideB step21.candidateFrame
  obtain ⟨a22, b22, step22⟩ := pairedStage22 rest bounds a21 b21 c.vsum_4 c.vsum_2 c.candidate_vsum_5 c.candidate_vsum_2 c.vmul_1 c.candidate_vmul_2
    (agree21 ⟨"vsum_4", "candidate_vsum_5", 16⟩ (by decide +kernel))
    (agree21 ⟨"vsum_2", "candidate_vsum_2", 16⟩ (by decide +kernel))
  have agree22 : ReadsAgree active23 a22 b22 :=
    prepend written22 active22 (by decide +kernel) (by decide +kernel) a21 b21 a22 b22
      agree21 step22.sameResult step22.originalFrame step22.candidateFrame
  have frameA22 : FrameOriginal writes23 baseA a22 :=
    prepend_frame_original written22 writes22 baseA a21 a22 frameA21 step22.originalFrame
  have frameB22 : FrameCandidate writes23 baseB b22 :=
    prepend_frame_candidate written22 writes22 baseB b21 b22 frameB21 step22.candidateFrame
  obtain ⟨a23, b23, step23⟩ := pairedStage23 rest bounds a22 b22 c.vmul_1 c.candidate_vmul_2 c.vsum_5 c.candidate_vsum_6
    (agree22 ⟨"vmul_1", "candidate_vmul_2", 16⟩ (by decide +kernel))
  have agree23 : ReadsAgree active24 a23 b23 :=
    prepend written23 active23 (by decide +kernel) (by decide +kernel) a22 b22 a23 b23
      agree22 step23.sameResult step23.originalFrame step23.candidateFrame
  have frameA23 : FrameOriginal writes24 baseA a23 :=
    prepend_frame_original written23 writes23 baseA a22 a23 frameA22 step23.originalFrame
  have frameB23 : FrameCandidate writes24 baseB b23 :=
    prepend_frame_candidate written23 writes23 baseB b22 b23 frameB22 step23.candidateFrame
  obtain ⟨a24, b24, step24⟩ := pairedStage24 rest bounds a23 b23 c.vclamp_min c.candidate_vclamp_min c.vmul_2 c.candidate_vmul_3
    (agree23 ⟨"vclamp_min", "candidate_vclamp_min", 1⟩ (by decide +kernel))
  have agree24 : ReadsAgree active25 a24 b24 :=
    prepend written24 active24 (by decide +kernel) (by decide +kernel) a23 b23 a24 b24
      agree23 step24.sameResult step24.originalFrame step24.candidateFrame
  have frameA24 : FrameOriginal writes25 baseA a24 :=
    prepend_frame_original written24 writes24 baseA a23 a24 frameA23 step24.originalFrame
  have frameB24 : FrameCandidate writes25 baseB b24 :=
    prepend_frame_candidate written24 writes24 baseB b23 b24 frameB23 step24.candidateFrame
  obtain ⟨a25, b25, step25⟩ := pairedStage25 rest bounds a24 b24 c.vmul_2 c.vclamp_min c.candidate_vmul_3 c.candidate_vclamp_min_1 c.vmul_3 c.candidate_vmul_4
    (agree24 ⟨"vmul_2", "candidate_vmul_3", 1⟩ (by decide +kernel))
    (agree24 ⟨"vclamp_min", "candidate_vclamp_min_1", 1⟩ (by decide +kernel))
  have agree25 : ReadsAgree active26 a25 b25 :=
    prepend written25 active25 (by decide +kernel) (by decide +kernel) a24 b24 a25 b25
      agree24 step25.sameResult step25.originalFrame step25.candidateFrame
  have frameA25 : FrameOriginal writes26 baseA a25 :=
    prepend_frame_original written25 writes25 baseA a24 a25 frameA24 step25.originalFrame
  have frameB25 : FrameCandidate writes26 baseB b25 :=
    prepend_frame_candidate written25 writes25 baseB b24 b25 frameB24 step25.candidateFrame
  obtain ⟨a26, b26, step26⟩ := pairedStage26 rest bounds a25 b25 c.vmul_3 c.candidate_vmul_4 c.vreciprocal c.candidate_vreciprocal
    (agree25 ⟨"vmul_3", "candidate_vmul_4", 1⟩ (by decide +kernel))
  have agree26 : ReadsAgree active27 a26 b26 :=
    prepend written26 active26 (by decide +kernel) (by decide +kernel) a25 b25 a26 b26
      agree25 step26.sameResult step26.originalFrame step26.candidateFrame
  have frameA26 : FrameOriginal writes27 baseA a26 :=
    prepend_frame_original written26 writes26 baseA a25 a26 frameA25 step26.originalFrame
  have frameB26 : FrameCandidate writes27 baseB b26 :=
    prepend_frame_candidate written26 writes26 baseB b25 b26 frameB25 step26.candidateFrame
  obtain ⟨a27, b27, step27⟩ := pairedStage27 rest bounds a26 b26 c.vreciprocal c.candidate_vreciprocal c.vmul_4 c.candidate_vmul_5
    (agree26 ⟨"vreciprocal", "candidate_vreciprocal", 1⟩ (by decide +kernel))
  have agree27 : ReadsAgree active28 a27 b27 :=
    prepend written27 active27 (by decide +kernel) (by decide +kernel) a26 b26 a27 b27
      agree26 step27.sameResult step27.originalFrame step27.candidateFrame
  have frameA27 : FrameOriginal writes28 baseA a27 :=
    prepend_frame_original written27 writes27 baseA a26 a27 frameA26 step27.originalFrame
  have frameB27 : FrameCandidate writes28 baseB b27 :=
    prepend_frame_candidate written27 writes27 baseB b26 b27 frameB26 step27.candidateFrame
  refine ⟨a27, b27, ?_, ?_, agree27, frameA27, frameB27⟩
  · simpa only [List.append_assoc] using step21.originalTrace.concat (step22.originalTrace.concat (step23.originalTrace.concat (step24.originalTrace.concat (step25.originalTrace.concat (step26.originalTrace.concat (step27.originalTrace))))))
  · simpa only [List.append_assoc] using step21.candidateTrace.concat (step22.candidateTrace.concat (step23.candidateTrace.concat (step24.candidateTrace.concat (step25.candidateTrace.concat (step26.candidateTrace.concat (step27.candidateTrace))))))

#axiomsClean runBlock21

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
