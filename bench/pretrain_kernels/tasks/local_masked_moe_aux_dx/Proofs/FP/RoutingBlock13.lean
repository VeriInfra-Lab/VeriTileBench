import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RemainingCapacity
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RoutingBlock09
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest13
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest14
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest15
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest16
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedNormalization

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

def active14 := written13 :: active13
def writes14 := written13 :: writes13
def active15 := written14 :: active14
def writes15 := written14 :: writes14
def active16 := written15 :: active15
def writes16 := written15 :: writes15
def active17 := written16 :: active16
def writes17 := written16 :: writes16
def active18 := written17 :: active17
def writes18 := written17 :: writes17

theorem runBlock13 (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active13 s t)
    (outsideA : FrameOriginal writes13 baseA s) (outsideB : FrameCandidate writes13 baseB t) :
    ∃ a b, Trace (model rest) bounds (original13.surfaceBody ++ original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ originalStages[17]!) s a ∧
      Trace (model rest) bounds (candidate13.surfaceBody ++ candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidateStages[17]!) t b ∧
      ReadsAgree active18 a b ∧ FrameOriginal writes18 baseA a ∧ FrameCandidate writes18 baseB b := by
  obtain ⟨a13, b13, step13⟩ := pairedStage13 rest bounds s t c.vscatter c.candidate_vscatter c.vto_copy_2 c.candidate_vto_copy_2
    (related ⟨"vscatter", "candidate_vscatter", 512⟩ (by decide +kernel))
  have agree13 : ReadsAgree active14 a13 b13 :=
    prepend written13 active13 (by decide +kernel) (by decide +kernel) s t a13 b13
      related step13.sameResult step13.originalFrame step13.candidateFrame
  have frameA13 : FrameOriginal writes14 baseA a13 :=
    prepend_frame_original written13 writes13 baseA s a13 outsideA step13.originalFrame
  have frameB13 : FrameCandidate writes14 baseB b13 :=
    prepend_frame_candidate written13 writes13 baseB t b13 outsideB step13.candidateFrame
  obtain ⟨a14, b14, step14⟩ := pairedStage14 rest bounds a13 b13 c.vge c.candidate_vge c.vbitwise_not c.candidate_vbitwise_not
    (agree13 ⟨"vge", "candidate_vge", 32⟩ (by decide +kernel))
  have agree14 : ReadsAgree active15 a14 b14 :=
    prepend written14 active14 (by decide +kernel) (by decide +kernel) a13 b13 a14 b14
      agree13 step14.sameResult step14.originalFrame step14.candidateFrame
  have frameA14 : FrameOriginal writes15 baseA a14 :=
    prepend_frame_original written14 writes14 baseA a13 a14 frameA13 step14.originalFrame
  have frameB14 : FrameCandidate writes15 baseB b14 :=
    prepend_frame_candidate written14 writes14 baseB b13 b14 frameB13 step14.candidateFrame
  obtain ⟨a15, b15, step15⟩ := pairedStage15 rest bounds a14 b14 c.vto_copy_2 c.vbitwise_not c.candidate_vto_copy_2 c.candidate_vbitwise_not c.vbitwise_and c.candidate_vmul
    (agree14 ⟨"vto_copy_2", "candidate_vto_copy_2", 512⟩ (by decide +kernel))
    (agree14 ⟨"vbitwise_not", "candidate_vbitwise_not", 32⟩ (by decide +kernel))
  have agree15 : ReadsAgree active16 a15 b15 :=
    prepend written15 active15 (by decide +kernel) (by decide +kernel) a14 b14 a15 b15
      agree14 step15.sameResult step15.originalFrame step15.candidateFrame
  have frameA15 : FrameOriginal writes16 baseA a15 :=
    prepend_frame_original written15 writes15 baseA a14 a15 frameA14 step15.originalFrame
  have frameB15 : FrameCandidate writes16 baseB b15 :=
    prepend_frame_candidate written15 writes15 baseB b14 b15 frameB14 step15.candidateFrame
  obtain ⟨a16, b16, step16⟩ := pairedStage16 rest bounds a15 b15 c.vdiv c.vbitwise_not c.candidate_vdiv c.candidate_vbitwise_not c.vmul c.candidate_vmul_1
    (agree15 ⟨"vdiv", "candidate_vdiv", 512⟩ (by decide +kernel))
    (agree15 ⟨"vbitwise_not", "candidate_vbitwise_not", 32⟩ (by decide +kernel))
  have agree16 : ReadsAgree active17 a16 b16 :=
    prepend written16 active16 (by decide +kernel) (by decide +kernel) a15 b15 a16 b16
      agree15 step16.sameResult step16.originalFrame step16.candidateFrame
  have frameA16 : FrameOriginal writes17 baseA a16 :=
    prepend_frame_original written16 writes16 baseA a15 a16 frameA15 step16.originalFrame
  have frameB16 : FrameCandidate writes17 baseB b16 :=
    prepend_frame_candidate written16 writes16 baseB b15 b16 frameB15 step16.candidateFrame
  obtain ⟨a17, b17, step17⟩ := pairedStage17 rest bounds a16 b16 c.vbitwise_and c.candidate_vmul c.vsum_2 c.candidate_vsum_2
    (agree16 ⟨"vbitwise_and", "candidate_vmul", 512⟩ (by decide +kernel))
  have agree17 : ReadsAgree active18 a17 b17 :=
    prepend written17 active17 (by decide +kernel) (by decide +kernel) a16 b16 a17 b17
      agree16 step17.sameResult step17.originalFrame step17.candidateFrame
  have frameA17 : FrameOriginal writes18 baseA a17 :=
    prepend_frame_original written17 writes17 baseA a16 a17 frameA16 step17.originalFrame
  have frameB17 : FrameCandidate writes18 baseB b17 :=
    prepend_frame_candidate written17 writes17 baseB b16 b17 frameB16 step17.candidateFrame
  refine ⟨a17, b17, ?_, ?_, agree17, frameA17, frameB17⟩
  · simpa only [List.append_assoc] using step13.originalTrace.concat (step14.originalTrace.concat (step15.originalTrace.concat (step16.originalTrace.concat (step17.originalTrace))))
  · simpa only [List.append_assoc] using step13.candidateTrace.concat (step14.candidateTrace.concat (step15.candidateTrace.concat (step16.candidateTrace.concat (step17.candidateTrace))))

#axiomsClean runBlock13

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
