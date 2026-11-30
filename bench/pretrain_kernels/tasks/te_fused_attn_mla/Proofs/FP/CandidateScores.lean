import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.CandidateStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.SoftmaxStage
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 27000000

def candidateScorePrefix : List ComputeStmt :=
  candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++
    candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem candidate_scores (rest : Algebra Carrier) (s : State Carrier)
    (inputQ : ∀ i : Fin 192, (s.mem "input0" i.val).read .bf16=value16 (queryWord i.val))
    (inputK : ∀ i, (s.mem "input1" i).read .bf16=value16 oneBF)
    (inputV : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    ∃ t, Trace (selected rest) bounds candidateScorePrefix s t ∧
      (∀ j : Fin 128, (t.mem "candidate_vmasked_fill" j.val).read .real=value32 (rowWord Bool.true j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 one16) := by
  obtain ⟨s0,t0,query,f0⟩ := candidate0_stage rest s 196608 (by decide +kernel) candidate0_width.symm
  obtain ⟨s1,t1,key,f1⟩ := candidate1_stage rest s0 196608 (by decide +kernel) candidate1_width.symm
  obtain ⟨s2,t2,f2,products⟩ := candidate2_execution rest s1 bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s3,t3,scale,f3⟩ := candidate3_stage rest s2 131072 (by decide +kernel) candidate3_width.symm
  obtain ⟨s4,t4,tri,f4⟩ := candidate4_stage rest s3 16384 (by decide +kernel) candidate4_width.symm
  obtain ⟨s5,t5,filled,f5⟩ := candidate5_stage rest s4 131072 (by decide +kernel) candidate5_width.symm
  have q (i : Fin 192) : (s1.mem "candidate_vto_copy" i.val).read .real=
      value32 (FP.cast .fp32 .ieeeValue (queryWord i.val)) := by
    rw [f1 _ _ (by decide)]
    let ix : Fin 196608 := ⟨i.val,i.isLt.trans (by decide)⟩
    apply readCell
    refine (query ix).trans ?_
    simp only [ix,first_q_address i,inputQ,cast_widen]
  have k (i : Fin 196608) : (s1.mem "candidate_vto_copy_1" i.val).read .real=
      value32 (FP.cast .fp32 .ieeeValue oneBF) := by
    apply readCell
    refine (key i).trans ?_
    simp only [f0 "input1" _ (by decide),inputK,cast_widen]
  have computed (j : Fin 128) : (s2.mem "candidate_vbmm" j.val).read .real=value32 largeSum := by
    have stored := (products 0 (by decide) ((0 : Fin 128),j,PUnit.unit)).trans
      (candidate2_first_scores rest s1 j q k)
    rw [first_offset] at stored
    change s2.mem "candidate_vbmm" j.val=Cell.mk .real (value32 largeSum) at stored
    exact readCell stored
  have scaled (j : Fin 128) : (s4.mem "candidate_vmul" j.val).read .real=value32 score32 := by
    rw [f4 _ _ (by decide)]
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (scale ix).trans ?_
    simp only [ix,first_address j,computed,stored_candidate_scale]
  have causal (j : Fin 128) : (s4.mem "candidate_vgt" j.val).read .bool=decide (j.val≠0) := by
    let ix : Fin 16384 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    exact (tri ix).trans (congrArg (Cell.mk .bool) (candidate_triangle_word j))
  refine ⟨s5,?_,?_,?_⟩
  · unfold candidateScorePrefix
    exact ((((t0.concat t1).concat t2).concat t3).concat t4).concat t5
  · intro j
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (filled ix).trans ?_
    simp only [ix,first_address j,first_triangle_address j,causal,scaled]
    exact congrArg (Cell.mk .real) (filled_candidate rest j.val)
  · intro i
    rw [f5 _ _ (by decide),f4 _ _ (by decide),f3 _ _ (by decide),f2 _ _ (Or.inl (by decide)),
      f1 _ _ (by decide),f0 _ _ (by decide)]
    exact inputV i

#axiomsClean candidate_scores
end
end VeriTile.Triton.FP.TEMlaPair.Forward
