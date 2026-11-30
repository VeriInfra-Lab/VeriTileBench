import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original4Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalMask
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original0Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original1Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original2Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original3Step

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] List.finRange TileShape.allIndices

def OriginalFlags (s : State Word) : Prop :=
  ∀ j : Fin 128, s.mem "vmasked_fill" j.val=bf16Cell (maskWord j)

theorem originalPrefix (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody) s t ∧
      QueryConcat t ∧ KeyConcat t ∧ OriginalFlags t ∧ ValueZeros t := by
  obtain ⟨s0,t0⟩ := stepOriginal0 rest b fit s
  have actual0 : s0=(runOriginal0 rest 1179648 s).val :=
    resultOfRun t0 (by rw [←widthOriginal0_exact]; exact (runOriginal0 rest 1179648 s).property)
  obtain ⟨s1,t1⟩ := stepOriginal1 rest b fit s0
  have actual1 : s1=(runOriginal1 rest 147456 s0).val :=
    resultOfRun t1 (by rw [←widthOriginal1_exact]; exact (runOriginal1 rest 147456 s0).property)
  obtain ⟨s2,t2⟩ := stepOriginal2 rest b fit s1
  have actual2 : s2=(runOriginal2 rest 16384 s1).val :=
    resultOfRun t2 (by rw [←widthOriginal2_exact]; exact (runOriginal2 rest 16384 s1).property)
  obtain ⟨s3,t3⟩ := stepOriginal3 rest b fit s2
  have actual3 : s3=(runOriginal3 rest 32768 s2).val :=
    resultOfRun t3 (by rw [←widthOriginal3_exact]; exact (runOriginal3 rest 32768 s2).property)
  have q0 : QueryConcat s0 := by
    intro i
    rw [actual0]
    exact original_query_prefix rest 1179648 s selected i (by have := i.isLt; omega)
  have q1 : QueryConcat s1 := by
    intro i
    rw [t1.frame "vcat" i.val (Or.inl (by decide))]
    exact q0 i
  have input1 : SelectedInputs s0 := by
    constructor
    · intro i; rw [t0.frame "input0" i (Or.inl (by decide))]; exact selected.query i
    · intro i; rw [t0.frame "input1" i (Or.inl (by decide))]; exact selected.key i
    · intro i; rw [t0.frame "input2" i (Or.inl (by decide))]; exact selected.queryValue i
    · intro i; rw [t0.frame "input3" i (Or.inl (by decide))]; exact selected.keyValue i
  have key : KeyConcat s1 := by
    intro j i
    rw [actual1]
    apply original_key_prefix rest 147456 s0 input1 j i
    have := j.isLt
    have := i.isLt
    omega
  have flags : ∀ j : Fin 128, s2.mem "vtriu" j.val=Cell.mk .bool (blockedKey j) := by
    intro j
    rw [actual2]
    exact original_mask_predicate rest 16384 s1 j (by have := j.isLt; omega)
  refine ⟨s3,t0.trace.concat (t1.trace.concat (t2.trace.concat t3.trace)),?_,?_,?_,?_⟩
  · intro i
    rw [t3.frame "vcat" i.val (Or.inl (by decide)),t2.frame "vcat" i.val (Or.inl (by decide))]
    exact q1 i
  · intro j i
    let addr := j.val*576+i.val
    change s3.mem "vcat_1" addr=_
    rw [t3.frame "vcat_1" addr (Or.inl (by decide)),t2.frame "vcat_1" addr (Or.inl (by decide))]
    exact key j i
  · intro j
    rw [actual3]
    exact original_mask_word rest 32768 s2 flags j (by have := j.isLt; omega)
  · intro i
    rw [t3.frame "input3" i (Or.inl (by decide)),t2.frame "input3" i (Or.inl (by decide)),
      t1.frame "input3" i (Or.inl (by decide)),t0.frame "input3" i (Or.inl (by decide))]
    exact selected.keyValue i

#axiomsClean originalPrefix

end
end VeriTile.Triton.FP.FA4MLA.Prefill
