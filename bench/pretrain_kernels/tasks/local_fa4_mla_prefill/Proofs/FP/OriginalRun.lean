import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalProbability
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original11Step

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

theorem original_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.Kernels.original.surfaceBody s t ∧ t.mem "out" 0=bf16Cell nan16 := by
  obtain ⟨s3,t0,q,k,flags,zeros3⟩ := originalPrefix rest b fit s selected
  obtain ⟨s4,t4⟩ := execute_original_matmul4 rest b s3 q k
    (fit "vcat" 1179648 (by decide)) (fit "vcat_1" 147456 (by decide)) (fit "vbmm" 262144 (by decide))
  have flags4 : OriginalFlags s4 := by
    intro j
    rw [t4.frame "vmasked_fill" j.val (by decide)]
    exact flags j
  have zeros4 : ValueZeros s4 := by
    intro j
    rw [t4.frame "input3" j (by decide)]
    exact zeros3 j
  obtain ⟨s7,t5,logits,zeros7⟩ := originalLogits rest b fit s4 t4.observed flags4 zeros4
  obtain ⟨s9,t8,prob,zeros9⟩ := originalProbability rest b fit s7 logits zeros7
  obtain ⟨s10,t10,_,obs⟩ := execute_original10_grouped rest b fit s9 prob zeros9
  obtain ⟨s11,t11⟩ := stepOriginal11 rest b fit s10
  have actual11 : s11=(runOriginal11 rest 1048576 s10).val :=
    resultOfRun t11 (by rw [←widthOriginal11_exact]; exact (runOriginal11 rest 1048576 s10).property)
  refine ⟨s11,?_,?_⟩
  · rw [original_source]
    simpa only [List.append_assoc] using t0.concat (t4.trace.concat (t5.concat (t8.concat (t10.concat t11.trace))))
  · rw [actual11]
    exact original_output0 rest 1048576 s10 obs (by decide)

#axiomsClean original_run

end
end VeriTile.Triton.FP.FA4MLA.Prefill
