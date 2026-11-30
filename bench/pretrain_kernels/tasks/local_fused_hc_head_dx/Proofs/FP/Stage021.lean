import bench.pretrain_kernels.tasks.local_fused_hc_head_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FP32AddressAdd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vmm_1_ptr : RegionName := "vmm_1"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = (tl.load($(vmul_3_ptr) + ((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (((((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))) / $(2048)) % $(4)) * $(2048)) + (((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))) % $(2048))), dtype=tl.float32) + tl.load($(vmm_1_ptr) + ((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))), dtype=tl.float32))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vadd_3_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 67108864=original21 := rfl

def widthCandidate21 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = (tl.load($(candidate_vmul_3_ptr) + ((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (((((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))) / $(2048)) % $(4)) * $(2048)) + (((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))) % $(2048))), dtype=tl.float32) + tl.load($(candidate_vmm_1_ptr) + ((((r21_z / $(33554432)) % $(2)) * $(33554432)) + (((r21_z / $(8192)) % $(4096)) * $(8192)) + (r21_z % $(8192))), dtype=tl.float32))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(candidate_vadd_3_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 67108864=candidate21 := rfl

open FP32AddressAdd (Registers sourceBody execution)

private def registers : Registers :=
  ⟨"r21_z", "r21_value", by decide⟩

private def slicedIndex := AddressPlan.headPermuted 33554432 8192 4
private def flatIndex := AddressPlan.rowMajor 33554432 8192

private theorem flat_index (i : Nat) : flatIndex.evaluate i = i % 67108864 :=
  AddressPlan.rowMajor4_eval i

private theorem sliced_index (i : Nat) : slicedIndex.evaluate i = i % 67108864 :=
  AddressPlan.headPermuted4_eval i

private theorem exact_original (rows : Nat) :
    sourceBody rows registers "vmul_3" "vmm_1" "vadd_3" slicedIndex flatIndex =
      (widthOriginal21 rows).surfaceBody := rfl

private theorem exact_candidate (rows : Nat) :
    sourceBody rows registers "candidate_vmul_3" "candidate_vmm_1" "candidate_vadd_3" slicedIndex flatIndex =
      (widthCandidate21 rows).surfaceBody := rfl

def written21 : RegionPair := ⟨"vadd_3","candidate_vadd_3",67108864⟩

theorem pairedAt21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 67108864) (cap_vmul_3 : 67108864 ≤ limits "vmul_3") (cap_vmm_1 : 67108864 ≤ limits "vmm_1") (cap_candidate_vmul_3 : 67108864 ≤ limits "candidate_vmul_3") (cap_candidate_vmm_1 : 67108864 ≤ limits "candidate_vmm_1") (cap_vadd_3 : 67108864 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 67108864 ≤ limits "candidate_vadd_3") (same0 : ∀ off, off < 67108864 → s.mem "vmul_3" off = t.mem "candidate_vmul_3" off) (same1 : ∀ off, off < 67108864 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal21 rows).surfaceBody (widthCandidate21 rows).surfaceBody
      ⟨"vadd_3","candidate_vadd_3",rows⟩ s t a b := by
  have firstBound (i : Fin rows) : slicedIndex.evaluate i.val < 67108864 := by
    rw [sliced_index]
    exact Nat.mod_lt _ (by decide)
  have secondBound (i : Fin rows) : flatIndex.evaluate i.val < 67108864 := by
    rw [flat_index]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨a, aTrace, aFrame, aWords⟩ :=
    execution (model rest) limits rows registers "vmul_3" "vmm_1" "vadd_3" slicedIndex flatIndex s
      (fun i => (firstBound i).trans_le cap_vmul_3) (fun i => (secondBound i).trans_le cap_vmm_1)
      (fit.trans cap_vadd_3)
  obtain ⟨b, bTrace, bFrame, bWords⟩ :=
    execution (model rest) limits rows registers "candidate_vmul_3" "candidate_vmm_1" "candidate_vadd_3"
      slicedIndex flatIndex t (fun i => (firstBound i).trans_le cap_candidate_vmul_3)
      (fun i => (secondBound i).trans_le cap_candidate_vmm_1) (fit.trans cap_candidate_vadd_3)
  rw [exact_original] at aTrace
  rw [exact_candidate] at bTrace
  refine ⟨a,b,aTrace,bTrace,?_,aFrame,bFrame⟩
  intro i inside
  change a.mem "vadd_3" i = b.mem "candidate_vadd_3" i
  let lane : Fin rows := ⟨i,inside⟩
  have addressFits : i % 67108864 < 67108864 := Nat.mod_lt _ (by decide)
  rw [← show lane.val = i from rfl, aWords lane, bWords lane, sliced_index, flat_index,
    same0 _ addressFits, same1 _ addressFits]

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_3 : 67108864 ≤ limits "vmul_3") (cap_vmm_1 : 67108864 ≤ limits "vmm_1") (cap_candidate_vmul_3 : 67108864 ≤ limits "candidate_vmul_3") (cap_candidate_vmm_1 : 67108864 ≤ limits "candidate_vmm_1") (cap_vadd_3 : 67108864 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 67108864 ≤ limits "candidate_vadd_3") (same0 : ∀ off, off < 67108864 → s.mem "vmul_3" off = t.mem "candidate_vmul_3" off) (same1 : ∀ off, off < 67108864 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  simpa only [widthOriginal21_exact,widthCandidate21_exact,written21] using
    pairedAt21 rest limits s t 67108864 (Nat.le_refl _) cap_vmul_3 cap_vmm_1 cap_candidate_vmul_3 cap_candidate_vmm_1 cap_vadd_3 cap_candidate_vadd_3 same0 same1

#axiomsClean pairedAt21

#axiomsClean pairedStage21
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDx
