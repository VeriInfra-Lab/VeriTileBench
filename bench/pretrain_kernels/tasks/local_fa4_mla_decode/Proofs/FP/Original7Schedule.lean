import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ValueProducts

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareOriginal7 in
theorem execute_original7_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (weights : OriginalWeights s) (values : ValueZeros s) :
    ∃ t, Trace (model rest) b original7.surfaceBody s t ∧ MatrixFrame "vbmm_1" s t ∧ (t.mem "vbmm_1" 0=bf16Cell referenceNan) := by
  let start := prepareOriginal7 rest 512 256 s
  have init : Trace (model rest) b (startOriginal7 512 256) s start.val :=
    ⟨start.property,safePrepareOriginal7 rest 512 256 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareOriginal7; rfl
  have frame : MatrixFrame "vbmm_1" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<32) (axes : AxesOriginal7 512 256 u) :
      ∃ t, Trace (model rest) b (bodyOriginal7 512 256) (u.setReg "r7_group" .nat [] (fun _=>g)) t ∧ AxesOriginal7 512 256 t ∧
        GroupFrame "vbmm_1" 512 g u t ∧ (g=0 → MatrixFrame "vbmm_1" s u → (t.mem "vbmm_1" 0=bf16Cell referenceNan)) := by
    obtain ⟨t,ran⟩ := original_dot_stepOrig7 rest b 512 256 u g axes (by decide) inside
      (fit "vto_copy_1" 8192 (by decide))
      (fit "input3" 524288 (by decide))
      (fit "vbmm_1" 16384 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior
    subst g
    have seen := ran.output ((0:Fin 1),(0:Fin 512),PUnit.unit)
    simp only [dotAddressOrig7,Nat.zero_mul,Nat.zero_add,Fin.val_zero] at seen
    have w : OriginalWeights u := by intro i; rw [prior "vto_copy_1" i.val (by decide)]; exact weights i
    have v : ValueZeros u := by intro i; rw [prior "input3" i (by decide)]; exact values i
    exact seen.trans (reference_value_product rest u w v)
  obtain ⟨t,tail,kept,seen⟩ := first_cell_after_grouped (model rest) b "r7_group" 32 512
    (by decide) (by decide) (bodyOriginal7 512 256) "vbmm_1" (bf16Cell referenceNan) (AxesOriginal7 512 256)
    s start.val (preparedOriginal7 rest 512 256 s) frame each
  refine ⟨t,?_,kept,seen⟩
  rw [←widthOriginal7_exact,splitOriginal7]
  exact init.concat tail

#axiomsClean execute_original7_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
