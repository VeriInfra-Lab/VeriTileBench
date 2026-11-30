import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RemainingCapacity
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RoutingBlock21
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest28
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest29
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest30
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest31
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest32
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest33
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest34

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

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

theorem runBlock28 (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active28 s t)
    (outsideA : FrameOriginal writes28 baseA s) (outsideB : FrameCandidate writes28 baseB t) :
    ∃ a b, Trace (model rest) bounds (original28.surfaceBody ++ original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++ original33.surfaceBody ++ original34.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody) t b ∧
      ReadsAgree active35 a b ∧ FrameOriginal writes35 baseA a ∧ FrameCandidate writes35 baseB b := by
  obtain ⟨a28, b28, step28⟩ := pairedStage28 rest bounds s t c.vsum_5 c.vmul_4 c.candidate_vsum_6 c.candidate_vmul_5 c.vmul_5 c.candidate_vmul_6
    (related ⟨"vsum_5", "candidate_vsum_6", 1⟩ (by decide +kernel))
    (related ⟨"vmul_4", "candidate_vmul_5", 1⟩ (by decide +kernel))
  have agree28 : ReadsAgree active29 a28 b28 :=
    prepend written28 active28 (by decide +kernel) (by decide +kernel) s t a28 b28
      related step28.sameResult step28.originalFrame step28.candidateFrame
  have frameA28 : FrameOriginal writes29 baseA a28 :=
    prepend_frame_original written28 writes28 baseA s a28 outsideA step28.originalFrame
  have frameB28 : FrameCandidate writes29 baseB b28 :=
    prepend_frame_candidate written28 writes28 baseB t b28 outsideB step28.candidateFrame
  obtain ⟨a29, b29, step29⟩ := pairedStage29 rest bounds a28 b28 c.vmul_4 c.candidate_vmul_5 c.vmul_6 c.candidate_vmul_7
    (agree28 ⟨"vmul_4", "candidate_vmul_5", 1⟩ (by decide +kernel))
  have agree29 : ReadsAgree active30 a29 b29 :=
    prepend written29 active29 (by decide +kernel) (by decide +kernel) a28 b28 a29 b29
      agree28 step29.sameResult step29.originalFrame step29.candidateFrame
  have frameA29 : FrameOriginal writes30 baseA a29 :=
    prepend_frame_original written29 writes29 baseA a28 a29 frameA28 step29.originalFrame
  have frameB29 : FrameCandidate writes30 baseB b29 :=
    prepend_frame_candidate written29 writes29 baseB b28 b29 frameB28 step29.candidateFrame
  obtain ⟨a30, b30, step30⟩ := pairedStage30 rest bounds a29 b29 c.vmul_6 c.vsum_2 c.candidate_vmul_7 c.candidate_vsum_2 c.vmul_7 c.candidate_vmul_8
    (agree29 ⟨"vmul_6", "candidate_vmul_7", 1⟩ (by decide +kernel))
    (agree29 ⟨"vsum_2", "candidate_vsum_2", 16⟩ (by decide +kernel))
  have agree30 : ReadsAgree active31 a30 b30 :=
    prepend written30 active30 (by decide +kernel) (by decide +kernel) a29 b29 a30 b30
      agree29 step30.sameResult step30.originalFrame step30.candidateFrame
  have frameA30 : FrameOriginal writes31 baseA a30 :=
    prepend_frame_original written30 writes30 baseA a29 a30 frameA29 step30.originalFrame
  have frameB30 : FrameCandidate writes31 baseB b30 :=
    prepend_frame_candidate written30 writes30 baseB b29 b30 frameB29 step30.candidateFrame
  obtain ⟨a31, b31, step31⟩ := pairedStage31 rest bounds a30 b30 c.vmul_7 c.vbitwise_not c.candidate_vmul_8 c.candidate_vbitwise_not c.vmul_8 c.candidate_vmul_9
    (agree30 ⟨"vmul_7", "candidate_vmul_8", 16⟩ (by decide +kernel))
    (agree30 ⟨"vbitwise_not", "candidate_vbitwise_not", 32⟩ (by decide +kernel))
  have agree31 : ReadsAgree active32 a31 b31 :=
    prepend written31 active31 (by decide +kernel) (by decide +kernel) a30 b30 a31 b31
      agree30 step31.sameResult step31.originalFrame step31.candidateFrame
  have frameA31 : FrameOriginal writes32 baseA a31 :=
    prepend_frame_original written31 writes31 baseA a30 a31 frameA30 step31.originalFrame
  have frameB31 : FrameCandidate writes32 baseB b31 :=
    prepend_frame_candidate written31 writes31 baseB b30 b31 frameB30 step31.candidateFrame
  obtain ⟨a32, b32, step32⟩ := pairedStage32 rest bounds a31 b31 c.vsigmoid c.vadd c.candidate_vsigmoid c.candidate_vadd c.vdiv_1 c.candidate_vdiv_1
    (agree31 ⟨"vsigmoid", "candidate_vsigmoid", 512⟩ (by decide +kernel))
    (agree31 ⟨"vadd", "candidate_vadd", 32⟩ (by decide +kernel))
  have agree32 : ReadsAgree active33 a32 b32 :=
    prepend written32 active32 (by decide +kernel) (by decide +kernel) a31 b31 a32 b32
      agree31 step32.sameResult step32.originalFrame step32.candidateFrame
  have frameA32 : FrameOriginal writes33 baseA a32 :=
    prepend_frame_original written32 writes32 baseA a31 a32 frameA31 step32.originalFrame
  have frameB32 : FrameCandidate writes33 baseB b32 :=
    prepend_frame_candidate written32 writes32 baseB b31 b32 frameB31 step32.candidateFrame
  obtain ⟨a33, b33, step33⟩ := pairedStage33 rest bounds a32 b32 c.vdiv_1 c.vadd c.candidate_vdiv_1 c.candidate_vadd c.vdiv_2 c.candidate_vdiv_2
    (agree32 ⟨"vdiv_1", "candidate_vdiv_1", 512⟩ (by decide +kernel))
    (agree32 ⟨"vadd", "candidate_vadd", 32⟩ (by decide +kernel))
  have agree33 : ReadsAgree active34 a33 b33 :=
    prepend written33 active33 (by decide +kernel) (by decide +kernel) a32 b32 a33 b33
      agree32 step33.sameResult step33.originalFrame step33.candidateFrame
  have frameA33 : FrameOriginal writes34 baseA a33 :=
    prepend_frame_original written33 writes33 baseA a32 a33 frameA32 step33.originalFrame
  have frameB33 : FrameCandidate writes34 baseB b33 :=
    prepend_frame_candidate written33 writes33 baseB b32 b33 frameB32 step33.candidateFrame
  obtain ⟨a34, b34, step34⟩ := pairedStage34 rest bounds a33 b33 c.vmul_8 c.candidate_vmul_9 c.vneg c.candidate_vneg
    (agree33 ⟨"vmul_8", "candidate_vmul_9", 512⟩ (by decide +kernel))
  have agree34 : ReadsAgree active35 a34 b34 :=
    prepend written34 active34 (by decide +kernel) (by decide +kernel) a33 b33 a34 b34
      agree33 step34.sameResult step34.originalFrame step34.candidateFrame
  have frameA34 : FrameOriginal writes35 baseA a34 :=
    prepend_frame_original written34 writes34 baseA a33 a34 frameA33 step34.originalFrame
  have frameB34 : FrameCandidate writes35 baseB b34 :=
    prepend_frame_candidate written34 writes34 baseB b33 b34 frameB33 step34.candidateFrame
  refine ⟨a34, b34, ?_, ?_, agree34, frameA34, frameB34⟩
  · simpa only [List.append_assoc] using step28.originalTrace.concat (step29.originalTrace.concat (step30.originalTrace.concat (step31.originalTrace.concat (step32.originalTrace.concat (step33.originalTrace.concat (step34.originalTrace))))))
  · simpa only [List.append_assoc] using step28.candidateTrace.concat (step29.candidateTrace.concat (step30.candidateTrace.concat (step31.candidateTrace.concat (step32.candidateTrace.concat (step33.candidateTrace.concat (step34.candidateTrace))))))

#axiomsClean runBlock28

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
