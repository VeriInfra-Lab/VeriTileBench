import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FP32AddressAdd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def widthOriginal30 (rows : Nat) : ComputeKernel :=
  let vmul_5_ptr : RegionName := "vmul_5"
  let vmm_1_ptr : RegionName := "vmm_1"
  let vadd_6_ptr : RegionName := "vadd_6"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(vmul_5_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (((((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))) / $(2048)) % $(8)) * $(2048)) + (((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))) % $(2048))), dtype=tl.float32) + tl.load($(vmm_1_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))), dtype=tl.float32))
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vadd_6_ptr) + r30_z, r30_value)
  }

theorem widthOriginal30_exact : widthOriginal30 134217728=original30 := rfl

def widthCandidate30 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(candidate_vmul_5_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (((((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))) / $(2048)) % $(8)) * $(2048)) + (((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))) % $(2048))), dtype=tl.float32) + tl.load($(candidate_vmm_1_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))), dtype=tl.float32))
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(candidate_vadd_6_ptr) + r30_z, r30_value)
  }

theorem widthCandidate30_exact : widthCandidate30 134217728=candidate30 := rfl

open FP32AddressAdd (Registers sourceBody execution)

private def registers : Registers :=
  ⟨"r30_z", "r30_value", by decide⟩

private def slicedIndex := AddressPlan.headPermuted 67108864 16384 8
private def flatIndex := AddressPlan.rowMajor 67108864 16384

private theorem flat_index (i : Nat) : flatIndex.evaluate i = i % 134217728 :=
  AddressPlan.rowMajor8_eval i

private theorem sliced_index (i : Nat) : slicedIndex.evaluate i = i % 134217728 :=
  AddressPlan.headPermuted8_eval i

private theorem exact_original (rows : Nat) :
    sourceBody rows registers "vmul_5" "vmm_1" "vadd_6" slicedIndex flatIndex =
      (widthOriginal30 rows).surfaceBody := rfl

private theorem exact_candidate (rows : Nat) :
    sourceBody rows registers "candidate_vmul_5" "candidate_vmm_1" "candidate_vadd_6" slicedIndex flatIndex =
      (widthCandidate30 rows).surfaceBody := rfl

def written30 : RegionPair := ⟨"vadd_6","candidate_vadd_6",134217728⟩

theorem pairedAt30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vmul_5 : 134217728 ≤ limits "vmul_5") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmul_5 : 134217728 ≤ limits "candidate_vmul_5") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (cap_vadd_6 : 134217728 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 134217728 ≤ limits "candidate_vadd_6") (same0 : ∀ off, off < 134217728 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 134217728 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal30 rows).surfaceBody (widthCandidate30 rows).surfaceBody
      ⟨"vadd_6","candidate_vadd_6",rows⟩ s t a b := by
  have firstBound (i : Fin rows) : slicedIndex.evaluate i.val < 134217728 := by
    rw [sliced_index]
    exact Nat.mod_lt _ (by decide)
  have secondBound (i : Fin rows) : flatIndex.evaluate i.val < 134217728 := by
    rw [flat_index]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨a, aTrace, aFrame, aWords⟩ :=
    execution (model rest) limits rows registers "vmul_5" "vmm_1" "vadd_6" slicedIndex flatIndex s
      (fun i => (firstBound i).trans_le cap_vmul_5) (fun i => (secondBound i).trans_le cap_vmm_1)
      (fit.trans cap_vadd_6)
  obtain ⟨b, bTrace, bFrame, bWords⟩ :=
    execution (model rest) limits rows registers "candidate_vmul_5" "candidate_vmm_1" "candidate_vadd_6"
      slicedIndex flatIndex t (fun i => (firstBound i).trans_le cap_candidate_vmul_5)
      (fun i => (secondBound i).trans_le cap_candidate_vmm_1) (fit.trans cap_candidate_vadd_6)
  rw [exact_original] at aTrace
  rw [exact_candidate] at bTrace
  refine ⟨a,b,aTrace,bTrace,?_,aFrame,bFrame⟩
  intro i inside
  change a.mem "vadd_6" i = b.mem "candidate_vadd_6" i
  let lane : Fin rows := ⟨i,inside⟩
  have addressFits : i % 134217728 < 134217728 := Nat.mod_lt _ (by decide)
  rw [← show lane.val = i from rfl, aWords lane, bWords lane, sliced_index, flat_index,
    same0 _ addressFits, same1 _ addressFits]

theorem pairedStage30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_5 : 134217728 ≤ limits "vmul_5") (cap_vmm_1 : 134217728 ≤ limits "vmm_1") (cap_candidate_vmul_5 : 134217728 ≤ limits "candidate_vmul_5") (cap_candidate_vmm_1 : 134217728 ≤ limits "candidate_vmm_1") (cap_vadd_6 : 134217728 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 134217728 ≤ limits "candidate_vadd_6") (same0 : ∀ off, off < 134217728 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 134217728 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits original30.surfaceBody candidate30.surfaceBody written30 s t a b := by
  simpa only [widthOriginal30_exact,widthCandidate30_exact,written30] using
    pairedAt30 rest limits s t 134217728 (Nat.le_refl _) cap_vmul_5 cap_vmm_1 cap_candidate_vmul_5 cap_candidate_vmm_1 cap_vadd_6 cap_candidate_vadd_6 same0 same1

#axiomsClean pairedAt30

#axiomsClean pairedStage30
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
