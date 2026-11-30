import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Block161

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

theorem execute (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (s : State Word) :
    ∃ a b, Trace (model rest) bounds VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_dx.Kernels.original.surfaceBody s a ∧
      Trace (model rest) bounds VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_dx.Kernels.candidate.surfaceBody s b ∧
      written162.ReadsAgree a b ∧ FrameOriginal writes163 s a ∧ FrameCandidate writes163 s b := by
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
  obtain ⟨a42,b42,traceA42,traceB42,read42,keepA42,keepB42⟩ :=
    executeBlock42 rest bounds caps s s a35 b35 read35 keepA35 keepB35
  obtain ⟨a49,b49,traceA49,traceB49,read49,keepA49,keepB49⟩ :=
    executeBlock49 rest bounds caps s s a42 b42 read42 keepA42 keepB42
  obtain ⟨a56,b56,traceA56,traceB56,read56,keepA56,keepB56⟩ :=
    executeBlock56 rest bounds caps s s a49 b49 read49 keepA49 keepB49
  obtain ⟨a63,b63,traceA63,traceB63,read63,keepA63,keepB63⟩ :=
    executeBlock63 rest bounds caps s s a56 b56 read56 keepA56 keepB56
  obtain ⟨a70,b70,traceA70,traceB70,read70,keepA70,keepB70⟩ :=
    executeBlock70 rest bounds caps s s a63 b63 read63 keepA63 keepB63
  obtain ⟨a77,b77,traceA77,traceB77,read77,keepA77,keepB77⟩ :=
    executeBlock77 rest bounds caps s s a70 b70 read70 keepA70 keepB70
  obtain ⟨a84,b84,traceA84,traceB84,read84,keepA84,keepB84⟩ :=
    executeBlock84 rest bounds caps s s a77 b77 read77 keepA77 keepB77
  obtain ⟨a91,b91,traceA91,traceB91,read91,keepA91,keepB91⟩ :=
    executeBlock91 rest bounds caps s s a84 b84 read84 keepA84 keepB84
  obtain ⟨a98,b98,traceA98,traceB98,read98,keepA98,keepB98⟩ :=
    executeBlock98 rest bounds caps s s a91 b91 read91 keepA91 keepB91
  obtain ⟨a105,b105,traceA105,traceB105,read105,keepA105,keepB105⟩ :=
    executeBlock105 rest bounds caps s s a98 b98 read98 keepA98 keepB98
  obtain ⟨a112,b112,traceA112,traceB112,read112,keepA112,keepB112⟩ :=
    executeBlock112 rest bounds caps s s a105 b105 read105 keepA105 keepB105
  obtain ⟨a119,b119,traceA119,traceB119,read119,keepA119,keepB119⟩ :=
    executeBlock119 rest bounds caps s s a112 b112 read112 keepA112 keepB112
  obtain ⟨a126,b126,traceA126,traceB126,read126,keepA126,keepB126⟩ :=
    executeBlock126 rest bounds caps s s a119 b119 read119 keepA119 keepB119
  obtain ⟨a133,b133,traceA133,traceB133,read133,keepA133,keepB133⟩ :=
    executeBlock133 rest bounds caps s s a126 b126 read126 keepA126 keepB126
  obtain ⟨a140,b140,traceA140,traceB140,read140,keepA140,keepB140⟩ :=
    executeBlock140 rest bounds caps s s a133 b133 read133 keepA133 keepB133
  obtain ⟨a147,b147,traceA147,traceB147,read147,keepA147,keepB147⟩ :=
    executeBlock147 rest bounds caps s s a140 b140 read140 keepA140 keepB140
  obtain ⟨a154,b154,traceA154,traceB154,read154,keepA154,keepB154⟩ :=
    executeBlock154 rest bounds caps s s a147 b147 read147 keepA147 keepB147
  obtain ⟨a161,b161,traceA161,traceB161,read161,keepA161,keepB161⟩ :=
    executeBlock161 rest bounds caps s s a154 b154 read154 keepA154 keepB154
  rw [original_source,candidate_source]
  simp only [List.append_assoc]
  have first := traceA0.concat (traceA7.concat (traceA14.concat (traceA21.concat (traceA28.concat (traceA35.concat (traceA42.concat (traceA49.concat (traceA56.concat (traceA63.concat (traceA70.concat (traceA77.concat (traceA84.concat (traceA91.concat (traceA98.concat (traceA105.concat (traceA112.concat (traceA119.concat (traceA126.concat (traceA133.concat (traceA140.concat (traceA147.concat (traceA154.concat (traceA161)))))))))))))))))))))))
  have second := traceB0.concat (traceB7.concat (traceB14.concat (traceB21.concat (traceB28.concat (traceB35.concat (traceB42.concat (traceB49.concat (traceB56.concat (traceB63.concat (traceB70.concat (traceB77.concat (traceB84.concat (traceB91.concat (traceB98.concat (traceB105.concat (traceB112.concat (traceB119.concat (traceB126.concat (traceB133.concat (traceB140.concat (traceB147.concat (traceB154.concat (traceB161)))))))))))))))))))))))
  refine ⟨a161,b161,?_,?_,read161 written162 (by simp [active163]),keepA161,keepB161⟩
  · simpa only [List.append_assoc] using first
  · simpa only [List.append_assoc] using second

#axiomsClean execute

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
