import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar67
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar68
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar69
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar70
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar71
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar72
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar73
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar74

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateOutput

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (captureWrite carryRead stepFrame)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

def code (cols : Nat) : List ComputeStmt :=
  [(CandidateScalar67.code 107712 cols).surfaceBody,
   (CandidateScalar68.code 107712 cols).surfaceBody,
   (CandidateScalar69.code 107712 cols).surfaceBody,
   (CandidateScalar70.code 107712 cols).surfaceBody,
   (CandidateScalar71.code 107712 cols).surfaceBody,
   (CandidateScalar72.code 107712 cols).surfaceBody,
   (CandidateScalar73.code 107712 cols).surfaceBody,
   (CandidateScalar74.code 107712 cols).surfaceBody].flatten

def requiredPorts : List RegionName := [
  "parameter0", "candidate_vbaddbmm_4", "candidate_vto_copy_4", "candidate_vmul_15",
  "candidate_vto_copy_5", "candidate_vto_copy_6", "candidate_vto_copy_7",
  "candidate_vfma_2", "candidate_vto_copy_8", "out"]

def writes : List Window := (requiredPorts.drop 2).map fun r => (r,107712)

theorem narrow_source : code 136 =
    (local_muon_fused_vs_loop.StageSources.candidateStages.drop 67).flatten := by
  simp only [code, CandidateScalar67.narrow_source, CandidateScalar68.narrow_source, CandidateScalar69.narrow_source, CandidateScalar70.narrow_source, CandidateScalar71.narrow_source, CandidateScalar72.narrow_source, CandidateScalar73.narrow_source, CandidateScalar74.narrow_source]
  rfl

theorem wide_source : code 264 =
    (local_muon_fused_vs_loop_wide.StageSources.candidateStages.drop 67).flatten := by
  simp only [code, CandidateScalar67.wide_source, CandidateScalar68.wide_source, CandidateScalar69.wide_source, CandidateScalar70.wide_source, CandidateScalar71.wide_source, CandidateScalar72.wide_source, CandidateScalar73.wide_source, CandidateScalar74.wide_source]
  rfl

private theorem decay_zero :
    FP.mul .ieeeValue zero32 (FP.round .fp32 .ieeeValue (9999 / 10000 : Rat)) = zero32 := by
  decide +kernel

private theorem cast_zero : to16 zero32 = zero16 := by
  decide +kernel

private theorem storedBF16 (word : FP.Value .bf16) : (store16 word).bf = word := rfl

private theorem storedFP32 (word : FP.Value .fp32) : (store32 word).f32 = word := rfl

attribute [local irreducible] CandidateScalar67.execute CandidateScalar68.execute CandidateScalar69.execute
  CandidateScalar70.execute CandidateScalar71.execute CandidateScalar72.execute
  CandidateScalar73.execute CandidateScalar74.execute in
theorem run_output (rest : Algebra Word) (b : RegionName → Nat) (cols : Nat)
    (layout : cols = 136 ∨ cols = 264) (s : State Word)
    (fits : ∀ r ∈ requiredPorts, 107712 ≤ b r)
    (param : ∀ i < 107712, s.mem "parameter0" i = Cell.mk .bf16 (store16 zero16))
    (normalized : ∀ i < 107712, s.mem "candidate_vbaddbmm_4" i =
      Cell.mk .bf16 (store16 (repeatGrowth 5 candidateStart))) :
    ∃ t, Trace (model rest) b (code cols) s t ∧
      (∀ i < 107712, t.mem "out" i = Cell.mk .bf16 (store16 candidateUpdate)) ∧
      Frames writes s t := by
  obtain ⟨copied, step0, read0⟩ := captureWrite (Cell.mk .real (store32 zero32))
    (CandidateScalar67.execute rest 107712 cols s)
    (CandidateScalar67.safe rest 107712 cols layout s b
      (fits "parameter0" (by decide)) (fits "candidate_vto_copy_4" (by decide)))
    (CandidateScalar67.frame rest 107712 cols s)
    (by simpa only [storedBF16, positive_zero_from_bf16] using
      (CandidateScalar67.words rest 107712 cols layout s
      (store16 zero16) param))
  obtain ⟨scaled, step1, read1⟩ := captureWrite (Cell.mk .real (store32 zero32))
    (CandidateScalar68.execute rest 107712 cols copied)
    (CandidateScalar68.safe rest 107712 cols layout copied b
      (fits "candidate_vto_copy_4" (by decide)) (fits "candidate_vmul_15" (by decide)))
    (CandidateScalar68.frame rest 107712 cols copied)
    (by simpa only [storedFP32, decay_zero] using
      (CandidateScalar68.words rest 107712 cols layout copied
      (store32 zero32) read0))
  obtain ⟨narrowed, step2, read2⟩ := captureWrite (Cell.mk .bf16 (store16 zero16))
    (CandidateScalar69.execute rest 107712 cols scaled)
    (CandidateScalar69.safe rest 107712 cols layout scaled b
      (fits "candidate_vmul_15" (by decide)) (fits "candidate_vto_copy_5" (by decide)))
    (CandidateScalar69.frame rest 107712 cols scaled)
    (by simpa only [storedFP32, cast_zero] using
      (CandidateScalar69.words rest 107712 cols layout scaled
      (store32 zero32) read1))
  obtain ⟨widened, step3, read3⟩ := captureWrite (Cell.mk .real (store32 zero32))
    (CandidateScalar70.execute rest 107712 cols narrowed)
    (CandidateScalar70.safe rest 107712 cols layout narrowed b
      (fits "candidate_vto_copy_5" (by decide)) (fits "candidate_vto_copy_6" (by decide)))
    (CandidateScalar70.frame rest 107712 cols narrowed)
    (by simpa only [storedBF16, positive_zero_from_bf16] using
      (CandidateScalar70.words rest 107712 cols layout narrowed
      (store16 zero16) read2))
  have stateBeforeTranspose := (stepFrame step0).append
    ((stepFrame step1).append ((stepFrame step2).append (stepFrame step3)))
  have normRead := carryRead stateBeforeTranspose (by decide) normalized
  obtain ⟨transposed, step4, read4⟩ := captureWrite (Cell.mk .real (store32 (to32 (repeatGrowth 5 candidateStart))))
    (CandidateScalar71.execute rest 107712 cols widened)
    (CandidateScalar71.safe rest 107712 cols layout widened b
      (fits "candidate_vbaddbmm_4" (by decide)) (fits "candidate_vto_copy_7" (by decide)))
    (CandidateScalar71.frame rest 107712 cols widened)
    (CandidateScalar71.words rest 107712 cols layout widened
      (store16 (repeatGrowth 5 candidateStart)) normRead)
  have parameterUnchanged := carryRead (stepFrame step4) (by decide) read3
  obtain ⟨fused, step5, read5⟩ := captureWrite (Cell.mk .real (store32 (FP.fma .ieeeValue updateScale (to32 (repeatGrowth 5 candidateStart)) zero32)))
    (CandidateScalar72.execute rest 107712 cols transposed)
    (CandidateScalar72.safe rest 107712 cols layout transposed b
      (fits "candidate_vto_copy_7" (by decide)) (fits "candidate_vto_copy_6" (by decide)) (fits "candidate_vfma_2" (by decide)))
    (CandidateScalar72.frame rest 107712 cols transposed)
    (CandidateScalar72.words rest 107712 cols layout transposed
      (store32 (to32 (repeatGrowth 5 candidateStart))) (store32 zero32) read4 parameterUnchanged)
  obtain ⟨rounded, step6, read6⟩ := captureWrite (Cell.mk .bf16 (store16 candidateUpdate))
    (CandidateScalar73.execute rest 107712 cols fused)
    (CandidateScalar73.safe rest 107712 cols layout fused b
      (fits "candidate_vfma_2" (by decide)) (fits "candidate_vto_copy_8" (by decide)))
    (CandidateScalar73.frame rest 107712 cols fused)
    (by simpa only [candidateUpdate] using
      (CandidateScalar73.words rest 107712 cols layout fused
      (store32 (FP.fma .ieeeValue updateScale (to32 (repeatGrowth 5 candidateStart)) zero32)) read5))
  obtain ⟨t, step7, read7⟩ := captureWrite (Cell.mk .bf16 (store16 candidateUpdate))
    (CandidateScalar74.execute rest 107712 cols rounded)
    (CandidateScalar74.safe rest 107712 cols layout rounded b
      (fits "candidate_vto_copy_8" (by decide)) (fits "out" (by decide)))
    (CandidateScalar74.frame rest 107712 cols rounded)
    (CandidateScalar74.words rest 107712 cols layout rounded
      (store16 candidateUpdate) read6)
  refine ⟨t, ?_, read7, ?_⟩
  · simpa only [code,List.flatten_cons,List.flatten_nil,List.append_nil] using
      step0.trace.concat (
      step1.trace.concat (
      step2.trace.concat (
      step3.trace.concat (
      step4.trace.concat (
      step5.trace.concat (
      step6.trace.concat (step7.trace)))))))
  · exact (stepFrame step0).append (
      (stepFrame step1).append (
      (stepFrame step2).append (
      (stepFrame step3).append (
      (stepFrame step4).append (
      (stepFrame step5).append (
      (stepFrame step6).append ((stepFrame step7))))))))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_output

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateOutput
