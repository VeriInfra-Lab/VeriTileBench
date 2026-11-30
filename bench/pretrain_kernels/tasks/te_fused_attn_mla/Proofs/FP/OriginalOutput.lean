import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.OriginalScores
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 26000000

def originalSuffix : List ComputeStmt :=
  original6.surfaceBody ++ original7.surfaceBody ++ original8.surfaceBody ++ original9.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem original_output (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 128, (s.mem "vto_copy" j.val).read .real=value32 (rowWord Bool.false j.val))
    (input : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    ∃ t, Trace (selected rest) bounds originalSuffix s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 nan16) := by
  obtain ⟨s6,t6,weights,f6⟩ := softmax_stage Bool.false rest original6 "vto_copy" "vsoftmax"
    131072 (by decide) original6_code (by decide +kernel) (by decide +kernel) s scores
  obtain ⟨s7,t7,rounded,f7⟩ := original7_stage rest s6 131072 (by decide +kernel) original7_width.symm
  obtain ⟨s8,t8,_,moved⟩ := original8_execution rest s7 bounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s9,t9,published,_⟩ := original9_stage rest s8 131072 (by decide +kernel) original9_width.symm
  have v (i : Nat) : (s7.mem "input2" i).read .bf16=value16 one16 := by
    rw [f7 _ _ (by decide),f6 _ _ (by decide)]
    exact input i
  have prob (j : Fin 128) : (s7.mem "vto_copy_1" j.val).read .bf16=value16 (probWord Bool.false j.val) := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (rounded ix).trans ?_
    simp only [ix,first_address j,weights,cast_narrow,probability_cast]
  have result : s8.mem "vbmm_1" 0=Cell.mk .bf16 (value16 nan16) := by
    have computed := moved 0 (by decide) ((0 : Fin 128),(0 : Fin 128),PUnit.unit)
    rw [zero_offset] at computed
    exact computed.trans (original8_first_output rest s7 (fun j=>prob j) v)
  refine ⟨s9,?_,?_⟩
  · unfold originalSuffix
    exact ((t6.concat t7).concat t8).concat t9
  · refine (published (0 : Fin 131072)).trans ?_
    change Cell.mk .bf16 ((s8.mem "vbmm_1" 0).read .bf16)=_
    rw [readCell result]

#axiomsClean original_output
end
end VeriTile.Triton.FP.TEMlaPair.Forward
