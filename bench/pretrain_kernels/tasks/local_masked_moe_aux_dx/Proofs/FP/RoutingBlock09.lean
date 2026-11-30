import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RemainingCapacity
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedSort
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedRest11
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedScatter

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

abbrev written12 := scatter12

def active10 := written9 :: active9
def writes10 := written9 :: writes9
def active11 := written10 :: active10
def writes11 := written10 :: writes10
def active12 := written11 :: active11
def writes12 := written11 :: writes11
def active13 := written12 :: active12
def writes13 := written12 :: writes12

theorem runBlock09 (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active9 s t)
    (outsideA : FrameOriginal writes9 baseA s) (outsideB : FrameCandidate writes9 baseB t) :
    ∃ a b, Trace (model rest) bounds (originalStages[9]! ++ originalStages[10]! ++ original11.surfaceBody ++ originalStages[12]!) s a ∧
      Trace (model rest) bounds (candidateStages[9]! ++ candidateStages[10]! ++ candidate11.surfaceBody ++ candidateStages[12]!) t b ∧
      ReadsAgree active13 a b ∧ FrameOriginal writes13 baseA a ∧ FrameCandidate writes13 baseB b := by
  obtain ⟨a9, b9, step9⟩ := pairedStage9 rest bounds s t ⟨c.vwhere, c.vsort_value, c.vsort_index⟩ ⟨c.candidate_vwhere, c.candidate_vsort_value, c.candidate_vsort_index⟩
    (related ⟨"vwhere", "candidate_vwhere", 512⟩ (by decide +kernel))
  have agree9 : ReadsAgree active10 a9 b9 :=
    prepend written9 active9 (by decide +kernel) (by decide +kernel) s t a9 b9
      related step9.sameResult step9.originalFrame step9.candidateFrame
  have frameA9 : FrameOriginal writes10 baseA a9 :=
    prepend_frame_original written9 writes9 baseA s a9 outsideA step9.originalFrame
  have frameB9 : FrameCandidate writes10 baseB b9 :=
    prepend_frame_candidate written9 writes9 baseB t b9 outsideB step9.candidateFrame
  obtain ⟨a10, b10, step10⟩ := pairedStage10 rest bounds a9 b9 ⟨c.vwhere, c.vsort_value, c.vsort_index⟩ ⟨c.candidate_vwhere, c.candidate_vsort_value, c.candidate_vsort_index⟩
    (agree9 ⟨"vwhere", "candidate_vwhere", 512⟩ (by decide +kernel))
  have agree10 : ReadsAgree active11 a10 b10 :=
    prepend written10 active10 (by decide +kernel) (by decide +kernel) a9 b9 a10 b10
      agree9 step10.sameResult step10.originalFrame step10.candidateFrame
  have frameA10 : FrameOriginal writes11 baseA a10 :=
    prepend_frame_original written10 writes10 baseA a9 a10 frameA9 step10.originalFrame
  have frameB10 : FrameCandidate writes11 baseB b10 :=
    prepend_frame_candidate written10 writes10 baseB b9 b10 frameB9 step10.candidateFrame
  obtain ⟨a11, b11, step11⟩ := pairedStage11 rest bounds a10 b10 c.vto_copy_1 c.candidate_vto_copy_1
  have agree11 : ReadsAgree active12 a11 b11 :=
    prepend written11 active11 (by decide +kernel) (by decide +kernel) a10 b10 a11 b11
      agree10 step11.sameResult step11.originalFrame step11.candidateFrame
  have frameA11 : FrameOriginal writes12 baseA a11 :=
    prepend_frame_original written11 writes11 baseA a10 a11 frameA10 step11.originalFrame
  have frameB11 : FrameCandidate writes12 baseB b11 :=
    prepend_frame_candidate written11 writes11 baseB b10 b11 frameB10 step11.candidateFrame
  obtain ⟨a12, b12, step12⟩ := pairedStage12 rest bounds a11 b11 c.vto_copy_1 c.vsort_index c.vscatter c.candidate_vto_copy_1 c.candidate_vsort_index c.candidate_vscatter
    (agree11 ⟨"vto_copy_1", "candidate_vto_copy_1", 512⟩ (by decide +kernel))
    (agree11 ⟨"vsort_index", "candidate_vsort_index", 512⟩ (by decide +kernel))
  have agree12 : ReadsAgree active13 a12 b12 :=
    prepend written12 active12 (by decide +kernel) (by decide +kernel) a11 b11 a12 b12
      agree11 step12.sameResult step12.originalFrame step12.candidateFrame
  have frameA12 : FrameOriginal writes13 baseA a12 :=
    prepend_frame_original written12 writes12 baseA a11 a12 frameA11 step12.originalFrame
  have frameB12 : FrameCandidate writes13 baseB b12 :=
    prepend_frame_candidate written12 writes12 baseB b11 b12 frameB11 step12.candidateFrame
  refine ⟨a12, b12, ?_, ?_, agree12, frameA12, frameB12⟩
  · simpa only [List.append_assoc] using step9.originalTrace.concat (step10.originalTrace.concat (step11.originalTrace.concat (step12.originalTrace)))
  · simpa only [List.append_assoc] using step9.candidateTrace.concat (step10.candidateTrace.concat (step11.candidateTrace.concat (step12.candidateTrace)))

#axiomsClean runBlock09

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
