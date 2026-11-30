import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ValueDotWords

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def ReferenceWeights (s : State Word) : Prop :=
  ∀ j : Fin 128, s.mem "vto_copy_1" j.val=bf16Cell nan16

def ValueZeros (s : State Word) : Prop :=
  ∀ j, s.mem "input3" j=bf16Cell plus16

theorem first_original_value_dot (rest : Algebra Word) (s : State Word)
    (weights : ReferenceWeights s) (zeros : ValueZeros s) :
    dotCell10 rest (queryMatrix10 (lanes:=128) s 0) (keyMatrix10 (lanes:=128) s 0)
      ((0:Fin 128),(0:Fin 512),PUnit.unit) = bf16Cell nan16 := by
  have probability (j : Fin 128) :
      (queryMatrix10 (lanes:=128) s 0 ((0:Fin 128),j,PUnit.unit)).bf=nan16 := by
    have hj := j.isLt
    have a : j.val/131072%2=0 := by omega
    have b : j.val/16384%8=0 := by omega
    have c : j.val/128%128=0 := by omega
    simp only [queryMatrix10,addressLeft10,Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,
      a,b,c,Nat.mod_eq_of_lt hj,weights j,read_bf16_cell,store16]
  have value (j : Fin 128) :
      (keyMatrix10 (lanes:=128) s 0 (j,(0:Fin 512),PUnit.unit)).bf=plus16 := by
    unfold keyMatrix10
    rw [zeros _]
    rfl
  unfold dotCell10
  rw [ordered_dot_bf16,nan_value_dot (by decide) _ _ _ _ probability value]
  rfl

attribute [local irreducible] prepareOriginal10 in
theorem execute_original10_grouped (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (weights : ReferenceWeights s) (valuesZero : ValueZeros s) :
    ∃ t, Trace (model rest) b original10.surfaceBody s t ∧ MatrixFrame "vbmm_1" s t ∧ t.mem "vbmm_1" 0=bf16Cell nan16 := by
  let a := prepareOriginal10 rest (128) (512) (128) s
  have init : Trace (model rest) b (startOriginal10 (128) (512) (128)) s a.val :=
    ⟨a.property,safePrepareOriginal10 rest (128) (512) (128) s b⟩
  have mem : a.val.mem=s.mem := by unfold a prepareOriginal10; rfl
  have frame : MatrixFrame "vbmm_1" s a.val := fun r i _ => congrFun (congrFun mem r) i
  have each (g : Nat) (u : State Word) (inside : g<16) (axes : AxesOriginal10 128 512 128 u) :
      ∃ t, Trace (model rest) b (bodyOriginal10 (128) (512) (128)) (u.setReg "r10_group" .nat [] (fun _=>g)) t
        ∧ AxesOriginal10 128 512 128 t ∧ GroupFrame "vbmm_1" 65536 g u t ∧
          (g=0 → MatrixFrame "vbmm_1" s u → t.mem "vbmm_1" 0=bf16Cell nan16) := by
    obtain ⟨t,ran⟩ := original_dot_step10 rest b (128) (512) (128) u g axes (by decide) (by decide) inside
      (fit "vto_copy_1" 262144 (by decide))
      (fit "input3" 131072 (by decide))
      (fit "vbmm_1" 1048576 (by decide))
    refine ⟨t,ran.trace,ran.axes,ran.frame,?_⟩
    intro first prior
    subst g
    have seen := ran.output ((0:Fin 128),(0:Fin 512),PUnit.unit)
    simp only [dotAddress10,Fin.val_zero,Nat.zero_mul,Nat.zero_add] at seen
    have p : ReferenceWeights u := by intro j; rw [prior "vto_copy_1" j.val (by decide)]; exact weights j
    have v : ValueZeros u := by intro j; rw [prior "input3" j (by decide)]; exact valuesZero j
    exact seen.trans (first_original_value_dot rest u p v)
  obtain ⟨t,tail,done,observed⟩ := first_cell_after_grouped (model rest) b "r10_group" 16 65536
    (by decide) (by decide) (bodyOriginal10 (128) (512) (128)) "vbmm_1" (bf16Cell nan16) (AxesOriginal10 128 512 128)
    s a.val (preparedOriginal10 rest (128) (512) (128) s) frame each
  refine ⟨t,?_,done,observed⟩
  rw [←widthOriginal10_exact,splitOriginal10]
  exact init.concat tail

#axiomsClean first_original_value_dot
#axiomsClean execute_original10_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
