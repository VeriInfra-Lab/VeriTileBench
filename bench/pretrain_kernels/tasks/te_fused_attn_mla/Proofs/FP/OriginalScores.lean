import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.OriginalStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.SoftmaxStage
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 27000000

def originalScorePrefix : List ComputeStmt :=
  original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++
    original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem original_scores (rest : Algebra Carrier) (s : State Carrier)
    (inputQ : ∀ i : Fin 192, (s.mem "input0" i.val).read .bf16=value16 (queryWord i.val))
    (inputK : ∀ i, (s.mem "input1" i).read .bf16=value16 oneBF)
    (inputV : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    ∃ t, Trace (selected rest) bounds originalScorePrefix s t ∧
      (∀ j : Fin 128, (t.mem "vto_copy" j.val).read .real=value32 (rowWord Bool.false j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 one16) := by
  obtain ⟨s0,t0,tri,f0⟩ := original0_stage rest s 16384 (by decide +kernel) original0_width.symm
  obtain ⟨s1,t1,mask,f1⟩ := original1_stage rest s0 32768 (by decide +kernel) original1_width.symm
  obtain ⟨s2,t2,f2,products⟩ := original2_execution rest s1 bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s3,t3,scale,f3⟩ := original3_stage rest s2 131072 (by decide +kernel) original3_width.symm
  obtain ⟨s4,t4,added,f4⟩ := original4_stage rest s3 131072 (by decide +kernel) original4_width.symm
  obtain ⟨s5,t5,widen,f5⟩ := original5_stage rest s4 131072 (by decide +kernel) original5_width.symm
  have q (i : Fin 192) : (s1.mem "input0" i.val).read .bf16=value16 (queryWord i.val) := by
    rw [f1 _ _ (by decide),f0 _ _ (by decide)]
    exact inputQ i
  have k (i : Nat) : (s1.mem "input1" i).read .bf16=value16 oneBF := by
    rw [f1 _ _ (by decide),f0 _ _ (by decide)]
    exact inputK i
  have narrowed (j : Fin 128) : (s2.mem "vbmm" j.val).read .bf16=value16 inf16 := by
    have stored := (products 0 (by decide) ((0 : Fin 128),j,PUnit.unit)).trans
      (original2_first_scores rest s1 j q k)
    rw [first_offset] at stored
    change s2.mem "vbmm" j.val=Cell.mk .bf16 (value16 inf16) at stored
    exact readCell stored
  have scaled (j : Fin 128) : (s3.mem "vmul" j.val).read .bf16=value16 inf16 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (scale ix).trans ?_
    simp only [ix,first_address j,narrowed,stored_original_scale]
  have rawMask (j : Fin 128) :
      (s0.mem "vtriu" j.val).read .bool = decide (j.val≠0) := by
    let ix : Fin 16384 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    exact (tri ix).trans (congrArg (Cell.mk .bool) (original_triangle_word j))
  have finiteMask (j : Fin 128) :
      (s1.mem "vmasked_fill" j.val).read .bf16=value16 (if decide (j.val≠0) then finiteMask16 else zero16) := by
    let ix : Fin 32768 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (mask ix).trans ?_
    simp only [ix,first_triangle_address j,rawMask]
    exact congrArg (Cell.mk .bf16) (mask_bf16 rest (decide (j.val≠0)))
  have summed (j : Fin 128) : (s4.mem "vadd" j.val).read .bf16=value16 inf16 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    have maskPresent : (s3.mem "vmasked_fill" j.val).read .bf16 =
        value16 (if decide (j.val≠0) then finiteMask16 else zero16) := by
      rw [f3 _ _ (by decide),f2 _ _ (Or.inl (by decide))]
      exact finiteMask j
    apply readCell
    refine (added ix).trans ?_
    simp only [ix,first_address j,first_mask_address j,scaled,maskPresent,stored_original_add]
  refine ⟨s5,?_,?_,?_⟩
  · unfold originalScorePrefix
    exact ((((t0.concat t1).concat t2).concat t3).concat t4).concat t5
  · intro j
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (widen ix).trans ?_
    simp only [ix,first_address j,summed,cast_widen,old_score_word.2.1,rowWord,Bool.false_eq_true,if_false]
  · intro i
    rw [f5 _ _ (by decide),f4 _ _ (by decide),f3 _ _ (by decide),f2 _ _ (Or.inl (by decide)),
      f1 _ _ (by decide),f0 _ _ (by decide)]
    exact inputV i

#axiomsClean original_scores
end
end VeriTile.Triton.FP.TEMlaPair.Forward
