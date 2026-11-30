import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ValueProducts
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original0Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original1Step

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_prefix (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody) s t ∧ (∀ j : Fin 256, t.mem "vbmm" j.val=bf16Cell positiveInf16) ∧ ValueZeros t := by
  obtain ⟨s0,t0⟩ := stepOriginal0 rest b fit s
  have actual0 : s0=(runOriginal0 rest 18432 s).val :=
    resultOfRun t0 (by rw [←widthOriginal0_exact]; exact (runOriginal0 rest 18432 s).property)
  obtain ⟨s1,t1⟩ := stepOriginal1 rest b fit s0
  have actual1 : s1=(runOriginal1 rest 589824 s0).val :=
    resultOfRun t1 (by rw [←widthOriginal1_exact]; exact (runOriginal1 rest 589824 s0).property)
  have q (i : Fin 576) : s0.mem "vcat" i.val=bf16Cell (qOperand i.val) := by
    rw [actual0]
    exact original_query_prefix rest 18432 s selected i (by have := i.isLt; omega)
  have q1 : QueryConcat s1 := by
    intro i
    rw [t1.frame "vcat" i.val (Or.inl (by decide))]
    exact q i
  have input1 : SelectedInputs s0 := by
    constructor
    · intro i; rw [t0.frame "input0" i (Or.inl (by decide))]; exact selected.query i
    · intro i; rw [t0.frame "input1" i (Or.inl (by decide))]; exact selected.key i
    · intro i; rw [t0.frame "input2" i (Or.inl (by decide))]; exact selected.queryValue i
    · intro i; rw [t0.frame "input3" i (Or.inl (by decide))]; exact selected.keyValue i
  have k1 : KeyConcat s1 := by
    intro j i
    rw [actual1]
    apply original_key_prefix rest 589824 s0 input1 j i
    have := j.isLt
    have := i.isLt
    omega
  obtain ⟨s2,t2,f2,seen⟩ := execute_original2_grouped rest b fit s1 q1 k1
  refine ⟨s2,t0.trace.concat (t1.trace.concat t2),seen,?_⟩
  intro i
  rw [f2 "input3" i (by decide),t1.frame "input3" i (Or.inl (by decide)),
    t0.frame "input3" i (Or.inl (by decide))]
  exact selected.keyValue i

#axiomsClean original_prefix
end
end VeriTile.Triton.FP.FA4MLA.Decode
