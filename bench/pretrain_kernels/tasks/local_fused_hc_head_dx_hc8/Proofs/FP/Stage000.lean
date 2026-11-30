import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.HeadCopyHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

open HeadCopyHc8 (copyWidth copyExecution)

def widthOriginal0 (rows : Nat) : ComputeKernel := copyWidth rows "input0" "vto_copy"
def widthCandidate0 (rows : Nat) : ComputeKernel := copyWidth rows "input0" "candidate_vto_copy"

theorem widthOriginal0_exact : widthOriginal0 134217728 = original0 := rfl
theorem widthCandidate0_exact : widthCandidate0 134217728 = candidate0 := rfl

def written0 : RegionPair := ⟨"vto_copy","candidate_vto_copy",134217728⟩

theorem pairedAt0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_input0 : 134217728 ≤ limits "input0") (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 134217728 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal0 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      ⟨"vto_copy","candidate_vto_copy",rows⟩ s t a b := by
  obtain ⟨a, traceA, frameA, wordsA⟩ :=
    copyExecution (model rest) limits rows "input0" "vto_copy" s cap_input0 (fit.trans cap_vto_copy)
  obtain ⟨b, traceB, frameB, wordsB⟩ :=
    copyExecution (model rest) limits rows "input0" "candidate_vto_copy" t
      cap_input0 (fit.trans cap_candidate_vto_copy)
  refine ⟨a, b, traceA, traceB, ?_, frameA, frameB⟩
  intro i within
  change a.mem "vto_copy" i = b.mem "candidate_vto_copy" i
  let lane : Fin rows := ⟨i,within⟩
  have addressFits : i % 134217728 < 134217728 := Nat.mod_lt i (by decide)
  rw [← show lane.val = i from rfl, wordsA lane, wordsB lane, same0 _ addressFits]

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 134217728 ≤ limits "input0") (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 134217728 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  simpa only [widthOriginal0_exact,widthCandidate0_exact,written0] using
    pairedAt0 rest limits s t 134217728 (Nat.le_refl _) cap_input0 cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedAt0

#axiomsClean pairedStage0
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
