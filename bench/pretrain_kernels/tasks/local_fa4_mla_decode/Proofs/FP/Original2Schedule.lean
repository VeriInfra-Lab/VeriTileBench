import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ScoreProducts

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame first_cell_after_grouped frame_after_grouped)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

attribute [local irreducible] prepareOriginal2 in
theorem execute_original2_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (query : QueryConcat s) (key : KeyConcat s) :
    ∃ t, Trace (model rest) b original2.surfaceBody s t ∧ MatrixFrame "vbmm" s t ∧ (∀ j : Fin 256, t.mem "vbmm" j.val=bf16Cell positiveInf16) := by
  let start := prepareOriginal2 rest 256 576 s
  have init : Trace (model rest) b (startOriginal2 256 576) s start.val :=
    ⟨start.property,safePrepareOriginal2 rest 256 576 s b⟩
  have mem : start.val.mem=s.mem := by unfold start prepareOriginal2; rfl
  have frame : MatrixFrame "vbmm" s start.val := fun r x _ => congrFun (congrFun mem r) x
  have each (g : Nat) (u : State Word) (inside : g<32) (axes : AxesOriginal2 256 576 u) :
      ∃ t, Trace (model rest) b (bodyOriginal2 256 576) (u.setReg "r2_group" .nat [] (fun _=>g)) t ∧ AxesOriginal2 256 576 t ∧
        GroupFrame "vbmm" 256 g u t ∧ (g=0 → MatrixFrame "vbmm" s u → (∀ j : Fin 256, t.mem "vbmm" j.val=bf16Cell positiveInf16)) := by
    obtain ⟨t,ran⟩ := original_dot_stepOrig2 rest b 256 576 u g axes (by decide) inside
      (fit "vcat" 18432 (by decide))
      (fit "vcat_1" 589824 (by decide))
      (fit "vbmm" 8192 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior j
    subst g
    have seen := ran.output ((0:Fin 1),j,PUnit.unit)
    simp only [dotAddressOrig2,Nat.zero_mul,Nat.zero_add,Fin.val_zero] at seen
    have q : QueryConcat u := by intro i; rw [prior "vcat" i.val (by decide)]; exact query i
    have k : KeyConcat u := by intro j i; rw [prior "vcat_1" (j.val*576+i.val) (by decide)]; exact key j i
    exact seen.trans (reference_score_row rest u q k j)
  obtain ⟨t,tail,kept,seen⟩ := first_row_after_grouped (model rest) b "r2_group" 32 256
    (by decide) 256 (by decide) (bodyOriginal2 256 576) "vbmm" (bf16Cell positiveInf16) (AxesOriginal2 256 576)
    s start.val (preparedOriginal2 rest 256 576 s) frame each
  refine ⟨t,?_,kept,seen⟩
  rw [←widthOriginal2_exact,splitOriginal2]
  exact init.concat tail

#axiomsClean execute_original2_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
