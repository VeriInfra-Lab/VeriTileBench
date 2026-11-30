import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.DotWords
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 26000000

def dvalueCandidateSuffix : List ComputeStmt :=
  candidate6.surfaceBody ++ candidate7.surfaceBody ++ valueCandidate8.surfaceBody ++ valueCandidate9.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem dvalue_candidate_output (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem "candidate_vmasked_fill" j.val).read .real=value32 (blockScore Bool.true (j.val/128) (j.val%128)))
    (input : ∀ i, (s.mem "input2" i).read .bf16=value16 zero16) :
    ∃ t, Trace (selected rest) bounds dvalueCandidateSuffix s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨s6,t6,weights,f6⟩ := dvalue_softmax_stage Bool.true rest candidate6 "candidate_vmasked_fill" "candidate_vsoftmax"
    131072 (by decide) candidate6_code (by decide +kernel) (by decide +kernel) s scores
  obtain ⟨s7,t7,rounded,f7⟩ := dValueCandidate7_stage rest s6 131072 (by decide +kernel) candidate7_width.symm
  obtain ⟨s8,t8,_,moved⟩ := valueCandidate8_execution rest s7 bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s9,t9,published,_⟩ := dValueCandidate9_stage rest s8 131072 (by decide +kernel) valueCandidate9_width.symm
  have v (i : Nat) : (s7.mem "input2" i).read .bf16=value16 zero16 := by
    rw [f7 _ _ (by decide),f6 _ _ (by decide)]
    exact input i
  have prob (j : Fin 16384) : (s7.mem "candidate_vto_copy_2" j.val).read .bf16=value16 (stagedProbability Bool.true (j.val/128) (j.val%128)) := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (rounded ix).trans ?_
    simp only [ix,block_copy_address j,weights,cast_narrow,stagedProbability]
  have result : s8.mem "candidate_vbmm_2" 0=Cell.mk .bf16 (value16 zero16) := by
    have computed := moved 0 (by decide) ((0 : Fin 128),(0 : Fin 128),PUnit.unit)
    rw [zero_offset] at computed
    exact computed.trans (value_candidate_first_word rest s7 prob v)
  refine ⟨s9,?_,?_⟩
  · unfold dvalueCandidateSuffix
    exact ((t6.concat t7).concat t8).concat t9
  · refine (published (0 : Fin 131072)).trans ?_
    change Cell.mk .bf16 ((s8.mem "candidate_vbmm_2" 0).read .bf16)=_
    rw [readCell result]

#axiomsClean dvalue_candidate_output
end
end VeriTile.Triton.FP.TEMlaPair.Forward
