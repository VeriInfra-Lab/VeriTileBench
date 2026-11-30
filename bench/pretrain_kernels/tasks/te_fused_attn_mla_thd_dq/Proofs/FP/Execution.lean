import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Block021

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

theorem execute (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (s : State Word) :
    ∃ a b, Trace (model rest) bounds VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd_dq.Kernels.original.surfaceBody s a ∧
      Trace (model rest) bounds VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd_dq.Kernels.candidate.surfaceBody s b ∧
      written24.ReadsAgree a b ∧ FrameOriginal writes25 s a ∧ FrameCandidate writes25 s b := by
  obtain ⟨a0,b0,traceA0,traceB0,read0,keepA0,keepB0⟩ :=
    executeBlock0 rest bounds caps s s s s (active_initial s) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  obtain ⟨a7,b7,traceA7,traceB7,read7,keepA7,keepB7⟩ :=
    executeBlock7 rest bounds caps s s a0 b0 read0 keepA0 keepB0
  obtain ⟨a14,b14,traceA14,traceB14,read14,keepA14,keepB14⟩ :=
    executeBlock14 rest bounds caps s s a7 b7 read7 keepA7 keepB7
  obtain ⟨a21,b21,traceA21,traceB21,read21,keepA21,keepB21⟩ :=
    executeBlock21 rest bounds caps s s a14 b14 read14 keepA14 keepB14
  rw [original_source,candidate_source]
  simp only [List.append_assoc]
  have first := traceA0.concat (traceA7.concat (traceA14.concat (traceA21)))
  have second := traceB0.concat (traceB7.concat (traceB14.concat (traceB21)))
  refine ⟨a21,b21,?_,?_,read21 written24 (by simp [active25]),keepA21,keepB21⟩
  · simpa only [List.append_assoc] using first
  · simpa only [List.append_assoc] using second

#axiomsClean execute

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
