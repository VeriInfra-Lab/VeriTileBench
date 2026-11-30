import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.BlockLayout
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientInputs
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 27000000


attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem gradient_candidate_scores (rest : Algebra Carrier) (s : State Carrier)
    (inputs : GradientInputs s) :
    ∃ t, Trace (selected rest) gradientBounds candidateScorePrefix s t ∧
      (∀ j : Fin 16384, (t.mem "candidate_vmasked_fill" j.val).read .real=value32 (blockScore Bool.true (j.val/128) (j.val%128))) ∧
      GradientInputs t ∧ GradientWidened t := by
  obtain ⟨s0,t0,query,f0⟩ := gradientCandidate0_stage rest s 196608 (by decide +kernel) candidate0_width.symm
  obtain ⟨s1,t1,key,f1⟩ := gradientCandidate1_stage rest s0 196608 (by decide +kernel) candidate1_width.symm
  obtain ⟨s2,t2,f2,products⟩ := candidate2_execution rest s1 gradientBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s3,t3,scale,f3⟩ := gradientCandidate3_stage rest s2 131072 (by decide +kernel) candidate3_width.symm
  obtain ⟨s4,t4,tri,f4⟩ := gradientCandidate4_stage rest s3 16384 (by decide +kernel) candidate4_width.symm
  obtain ⟨s5,t5,filled,f5⟩ := gradientCandidate5_stage rest s4 131072 (by decide +kernel) candidate5_width.symm
  have q (i : Fin 196608) : (s1.mem "candidate_vto_copy" i.val).read .real=
      value32 (FP.cast .fp32 .ieeeValue (queryInput i.val)) := by
    rw [f1 _ _ (by decide)]
    apply readCell
    refine (query i).trans ?_
    simp only [first_k_address i,inputs.q,cast_widen]
  have k (i : Fin 196608) : (s1.mem "candidate_vto_copy_1" i.val).read .real=
      value32 (FP.cast .fp32 .ieeeValue oneBF) := by
    apply readCell
    refine (key i).trans ?_
    simp only [f0 "input1" _ (by decide),inputs.k,cast_widen]
  have computed (j : Fin 16384) : (s2.mem "candidate_vbmm" j.val).read .real=value32 largeSum := by
    have stored := (products 0 (by decide) (blockRow j,blockKey j,PUnit.unit)).trans
      (candidate2_row_scores rest s1 (blockRow j) (blockKey j) q k)
    rw [block_offset,offset_for_block] at stored
    change s2.mem "candidate_vbmm" j.val=Cell.mk .real (value32 largeSum) at stored
    exact readCell stored
  have scaled (j : Fin 16384) : (s4.mem "candidate_vmul" j.val).read .real=value32 score32 := by
    rw [f4 _ _ (by decide)]
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (scale ix).trans ?_
    simp only [ix,block_copy_address j,computed,stored_candidate_scale]
  have causal (j : Fin 16384) : (s4.mem "candidate_vgt" j.val).read .bool= !visible (j.val/128) (j.val%128) := by
    apply readCell
    exact (tri j).trans (congrArg (Cell.mk .bool) (candidate_block_masked j))
  refine ⟨s5,?_,?_,?_⟩
  · unfold candidateScorePrefix
    exact ((((t0.concat t1).concat t2).concat t3).concat t4).concat t5
  · intro j
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (filled ix).trans ?_
    simp only [ix,block_copy_address j,block_triangle_address j,causal,scaled]
    exact congrArg (Cell.mk .real) (stored_causal rest (j.val/128) (j.val%128))
  · have preserved : GradientInputs s5 := by
      apply inputs.frame
      intro r source i
      rcases source with equal | equal | equal | equal <;> subst r <;>
        rw [f5 _ _ (by decide),f4 _ _ (by decide),f3 _ _ (by decide),f2 _ _ (Or.inl (by decide)),
            f1 _ _ (by decide),f0 _ _ (by decide)]
    refine ⟨preserved,?_⟩
    apply (GradientWidened.mk q k).frame
    intro r source i
    rcases source with equal | equal <;> subst r <;>
      rw [f5 _ _ (by decide),f4 _ _ (by decide),f3 _ _ (by decide),f2 _ _ (Or.inl (by decide))]

#axiomsClean gradient_candidate_scores
end
end VeriTile.Triton.FP.TEMlaPair.Forward
