import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Block035

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

theorem execute (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (s : State Word) :
    ∃ a b, Trace (model rest) bounds VeriTile.Bench.PretrainKernels.local_fused_hc_pre_dx_hc8.Kernels.original.surfaceBody s a ∧
      Trace (model rest) bounds VeriTile.Bench.PretrainKernels.local_fused_hc_pre_dx_hc8.Kernels.candidate.surfaceBody s b ∧
      written40.ReadsAgree a b ∧ FrameOriginal writes41 s a ∧ FrameCandidate writes41 s b := by
  obtain ⟨a0,b0,traceA0,traceB0,read0,keepA0,keepB0⟩ :=
    executeBlock0 rest bounds caps s s s s (active_initial s) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  obtain ⟨a7,b7,traceA7,traceB7,read7,keepA7,keepB7⟩ :=
    executeBlock7 rest bounds caps s s a0 b0 read0 keepA0 keepB0
  obtain ⟨a14,b14,traceA14,traceB14,read14,keepA14,keepB14⟩ :=
    executeBlock14 rest bounds caps s s a7 b7 read7 keepA7 keepB7
  obtain ⟨a21,b21,traceA21,traceB21,read21,keepA21,keepB21⟩ :=
    executeBlock21 rest bounds caps s s a14 b14 read14 keepA14 keepB14
  obtain ⟨a28,b28,traceA28,traceB28,read28,keepA28,keepB28⟩ :=
    executeBlock28 rest bounds caps s s a21 b21 read21 keepA21 keepB21
  obtain ⟨a35,b35,traceA35,traceB35,read35,keepA35,keepB35⟩ :=
    executeBlock35 rest bounds caps s s a28 b28 read28 keepA28 keepB28
  rw [original_source,candidate_source]
  simp only [List.append_assoc]
  have first := traceA0.concat (traceA7.concat (traceA14.concat (traceA21.concat (traceA28.concat (traceA35)))))
  have second := traceB0.concat (traceB7.concat (traceB14.concat (traceB21.concat (traceB28.concat (traceB35)))))
  refine ⟨a35,b35,?_,?_,read35 written40 (by simp [active41]),keepA35,keepB35⟩
  · simpa only [List.append_assoc] using first
  · simpa only [List.append_assoc] using second

#axiomsClean execute

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
