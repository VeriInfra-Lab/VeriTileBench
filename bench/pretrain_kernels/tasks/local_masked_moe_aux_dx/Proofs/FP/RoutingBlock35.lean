import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RemainingCapacity
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RoutingBlock28
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest35
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest36
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest37
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest38
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest39
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest40
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest41

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

def active36 := written35 :: active35
def writes36 := written35 :: writes35
def active37 := written36 :: active36
def writes37 := written36 :: writes36
def active38 := written37 :: active37
def writes38 := written37 :: writes37
def active39 := written38 :: active38
def writes39 := written38 :: writes38
def active40 := written39 :: active39
def writes40 := written39 :: writes39
def active41 := written40 :: active40
def writes41 := written40 :: writes40
def active42 := written41 :: active41
def writes42 := written41 :: writes41

theorem runBlock35 (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active35 s t)
    (outsideA : FrameOriginal writes35 baseA s) (outsideB : FrameCandidate writes35 baseB t) :
    ∃ a b, Trace (model rest) bounds (original35.surfaceBody ++ original36.surfaceBody ++ original37.surfaceBody ++ original38.surfaceBody ++ original39.surfaceBody ++ original40.surfaceBody ++ original41.surfaceBody) s a ∧
      Trace (model rest) bounds (candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody) t b ∧
      ReadsAgree active42 a b ∧ FrameOriginal writes42 baseA a ∧ FrameCandidate writes42 baseB b := by
  obtain ⟨a35, b35, step35⟩ := pairedStage35 rest bounds s t c.vneg c.vdiv_2 c.candidate_vneg c.candidate_vdiv_2 c.vmul_9 c.candidate_vmul_10
    (related ⟨"vneg", "candidate_vneg", 512⟩ (by decide +kernel))
    (related ⟨"vdiv_2", "candidate_vdiv_2", 512⟩ (by decide +kernel))
  have agree35 : ReadsAgree active36 a35 b35 :=
    prepend written35 active35 (by decide +kernel) (by decide +kernel) s t a35 b35
      related step35.sameResult step35.originalFrame step35.candidateFrame
  have frameA35 : FrameOriginal writes36 baseA a35 :=
    prepend_frame_original written35 writes35 baseA s a35 outsideA step35.originalFrame
  have frameB35 : FrameCandidate writes36 baseB b35 :=
    prepend_frame_candidate written35 writes35 baseB t b35 outsideB step35.candidateFrame
  obtain ⟨a36, b36, step36⟩ := pairedStage36 rest bounds a35 b35 c.vmul_8 c.vadd c.candidate_vmul_9 c.candidate_vadd c.vdiv_3 c.candidate_vdiv_3
    (agree35 ⟨"vmul_8", "candidate_vmul_9", 512⟩ (by decide +kernel))
    (agree35 ⟨"vadd", "candidate_vadd", 32⟩ (by decide +kernel))
  have agree36 : ReadsAgree active37 a36 b36 :=
    prepend written36 active36 (by decide +kernel) (by decide +kernel) a35 b35 a36 b36
      agree35 step36.sameResult step36.originalFrame step36.candidateFrame
  have frameA36 : FrameOriginal writes37 baseA a36 :=
    prepend_frame_original written36 writes36 baseA a35 a36 frameA35 step36.originalFrame
  have frameB36 : FrameCandidate writes37 baseB b36 :=
    prepend_frame_candidate written36 writes36 baseB b35 b36 frameB35 step36.candidateFrame
  obtain ⟨a37, b37, step37⟩ := pairedStage37 rest bounds a36 b36 c.vmul_9 c.candidate_vmul_10 c.vsum_6 c.candidate_vsum_7
    (agree36 ⟨"vmul_9", "candidate_vmul_10", 512⟩ (by decide +kernel))
  have agree37 : ReadsAgree active38 a37 b37 :=
    prepend written37 active37 (by decide +kernel) (by decide +kernel) a36 b36 a37 b37
      agree36 step37.sameResult step37.originalFrame step37.candidateFrame
  have frameA37 : FrameOriginal writes38 baseA a37 :=
    prepend_frame_original written37 writes37 baseA a36 a37 frameA36 step37.originalFrame
  have frameB37 : FrameCandidate writes38 baseB b37 :=
    prepend_frame_candidate written37 writes37 baseB b36 b37 frameB36 step37.candidateFrame
  obtain ⟨a38, b38, step38⟩ := pairedStage38 rest bounds a37 b37 c.vdiv_3 c.vsum_6 c.candidate_vdiv_3 c.candidate_vsum_7 c.vadd_1 c.candidate_vadd_1
    (agree37 ⟨"vdiv_3", "candidate_vdiv_3", 512⟩ (by decide +kernel))
    (agree37 ⟨"vsum_6", "candidate_vsum_7", 32⟩ (by decide +kernel))
  have agree38 : ReadsAgree active39 a38 b38 :=
    prepend written38 active38 (by decide +kernel) (by decide +kernel) a37 b37 a38 b38
      agree37 step38.sameResult step38.originalFrame step38.candidateFrame
  have frameA38 : FrameOriginal writes39 baseA a38 :=
    prepend_frame_original written38 writes38 baseA a37 a38 frameA37 step38.originalFrame
  have frameB38 : FrameCandidate writes39 baseB b38 :=
    prepend_frame_candidate written38 writes38 baseB b37 b38 frameB37 step38.candidateFrame
  obtain ⟨a39, b39, step39⟩ := pairedStage39 rest bounds a38 b38 c.vadd_1 c.vsigmoid c.candidate_vadd_1 c.candidate_vsigmoid c.vsigmoid_backward c.candidate_vsigmoid_backward
    (agree38 ⟨"vadd_1", "candidate_vadd_1", 512⟩ (by decide +kernel))
    (agree38 ⟨"vsigmoid", "candidate_vsigmoid", 512⟩ (by decide +kernel))
  have agree39 : ReadsAgree active40 a39 b39 :=
    prepend written39 active39 (by decide +kernel) (by decide +kernel) a38 b38 a39 b39
      agree38 step39.sameResult step39.originalFrame step39.candidateFrame
  have frameA39 : FrameOriginal writes40 baseA a39 :=
    prepend_frame_original written39 writes39 baseA a38 a39 frameA38 step39.originalFrame
  have frameB39 : FrameCandidate writes40 baseB b39 :=
    prepend_frame_candidate written39 writes39 baseB b38 b39 frameB38 step39.candidateFrame
  obtain ⟨a40, b40, step40⟩ := pairedStage40 rest bounds a39 b39 c.vsigmoid_backward c.candidate_vsigmoid_backward c.vto_copy_3 c.candidate_vto_copy_3
    (agree39 ⟨"vsigmoid_backward", "candidate_vsigmoid_backward", 512⟩ (by decide +kernel))
  have agree40 : ReadsAgree active41 a40 b40 :=
    prepend written40 active40 (by decide +kernel) (by decide +kernel) a39 b39 a40 b40
      agree39 step40.sameResult step40.originalFrame step40.candidateFrame
  have frameA40 : FrameOriginal writes41 baseA a40 :=
    prepend_frame_original written40 writes40 baseA a39 a40 frameA39 step40.originalFrame
  have frameB40 : FrameCandidate writes41 baseB b40 :=
    prepend_frame_candidate written40 writes40 baseB b39 b40 frameB39 step40.candidateFrame
  obtain ⟨a41, b41, step41⟩ := pairedStage41 rest bounds a40 b40 c.vto_copy_3 c.candidate_vto_copy_3 c.out
    (agree40 ⟨"vto_copy_3", "candidate_vto_copy_3", 512⟩ (by decide +kernel))
  have agree41 : ReadsAgree active42 a41 b41 :=
    prepend written41 active41 (by decide +kernel) (by decide +kernel) a40 b40 a41 b41
      agree40 step41.sameResult step41.originalFrame step41.candidateFrame
  have frameA41 : FrameOriginal writes42 baseA a41 :=
    prepend_frame_original written41 writes41 baseA a40 a41 frameA40 step41.originalFrame
  have frameB41 : FrameCandidate writes42 baseB b41 :=
    prepend_frame_candidate written41 writes41 baseB b40 b41 frameB40 step41.candidateFrame
  refine ⟨a41, b41, ?_, ?_, agree41, frameA41, frameB41⟩
  · simpa only [List.append_assoc] using step35.originalTrace.concat (step36.originalTrace.concat (step37.originalTrace.concat (step38.originalTrace.concat (step39.originalTrace.concat (step40.originalTrace.concat (step41.originalTrace))))))
  · simpa only [List.append_assoc] using step35.candidateTrace.concat (step36.candidateTrace.concat (step37.candidateTrace.concat (step38.candidateTrace.concat (step39.candidateTrace.concat (step40.candidateTrace.concat (step41.candidateTrace))))))

#axiomsClean runBlock35

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
