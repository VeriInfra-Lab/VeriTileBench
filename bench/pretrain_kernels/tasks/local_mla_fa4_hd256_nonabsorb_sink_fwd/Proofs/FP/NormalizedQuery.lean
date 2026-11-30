import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryNormalization
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedQuery

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen16 one16 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open QueryNormalization

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000

private theorem outside_name (r : RegionName) (i : Nat) (writes : List (RegionName × Nat))
    (absent : r ∉ writes.map Prod.fst) : Outside writes r i := by
  intro w present
  left
  intro same
  exact absent (List.mem_map.mpr ⟨w,present,same.symm⟩)

private theorem retain_words {s t : State Word} {writes : List (RegionName × Nat)}
    {r : RegionName} {n : Nat} {value : Nat → Cell Word} (frame : Frames writes s t)
    (absent : r ∉ writes.map Prod.fst) (before : MemoryAs s r n value) : MemoryAs t r n value := by
  intro i hi
  exact (frame r i (outside_name r i writes absent)).trans (before i hi)

private theorem one_write {s t : State Word} {r : RegionName} {n : Nat}
    (certified : ∀ r' i, r' ≠ r ∨ n ≤ i → t.mem r' i = s.mem r' i) :
    Frames [(r,n)] s t := by
  intro r' i outside
  exact certified r' i (outside (r,n) (by simp))

abbrev bounds := WitnessInput.bounds

def originalWrites : List (RegionName × Nat) :=
  [("vto_copy_18",65536), ("vpow_1",65536), ("vmean",256), ("vadd_2",256), ("vrsqrt",256), ("vmul_8",65536), ("vmul_9",65536)]

private theorem original_source :
    (Kernels.original.surfaceBody.drop 107).take 36 =
      (Widen.code Widen.originalLayout 65536).surfaceBody ++
      ((Square.code Square.originalLayout 65536).surfaceBody ++
      ((Mean.code Mean.originalLayout 256).surfaceBody ++
      ((AddEpsilon.code AddEpsilon.originalLayout 256).surfaceBody ++
      ((ReciprocalRoot.code ReciprocalRoot.originalLayout 256).surfaceBody ++
      ((Normalize.code Normalize.originalLayout 65536).surfaceBody ++
      ((Scale.code Scale.originalLayout 65536).surfaceBody)))))) := rfl

attribute [local irreducible] Widen.run Square.run Mean.run AddEpsilon.run
  ReciprocalRoot.run Normalize.run Scale.run in
theorem original_normalizes (rest : Algebra Word) (s : State Word)
    (product : MemoryAs s "vmm" 65536 (fun _ => bf sixteen16))
    (coefficients : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.original.surfaceBody.drop 107).take 36) s t ∧
      MemoryAs t "vmul_9" 65536 (fun _ => fp one32) ∧ Frames originalWrites s t := by
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let stage0 := Widen.run Widen.originalLayout primitive 65536 s
  have trace0 : Trace (SinkPreparation.model rest) bounds
      (Widen.code Widen.originalLayout 65536).surfaceBody s stage0.val :=
    ⟨stage0.property, Widen.safe Widen.originalLayout primitive 65536 s bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f0 : Frames [(Widen.originalLayout.result,65536)] s stage0.val :=
    one_write (Widen.frame Widen.originalLayout primitive 65536 s)
  have words0 := Widen.words Widen.originalLayout primitive 65536 s (Nat.le_refl _) product
  let stage1 := Square.run Square.originalLayout primitive 65536 stage0.val
  have trace1 : Trace (SinkPreparation.model rest) bounds
      (Square.code Square.originalLayout 65536).surfaceBody stage0.val stage1.val :=
    ⟨stage1.property, Square.safe Square.originalLayout primitive 65536 stage0.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f1 : Frames [(Square.originalLayout.result,65536)] stage0.val stage1.val :=
    one_write (Square.frame Square.originalLayout primitive 65536 stage0.val)
  have words1 := Square.words Square.originalLayout primitive 65536 stage0.val (Nat.le_refl _) words0
  let stage2 := Mean.run Mean.originalLayout primitive 256 stage1.val
  have trace2 : Trace (SinkPreparation.model rest) bounds
      (Mean.code Mean.originalLayout 256).surfaceBody stage1.val stage2.val :=
    ⟨stage2.property, Mean.safe Mean.originalLayout primitive 256 stage1.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f2 : Frames [(Mean.originalLayout.result,256)] stage1.val stage2.val :=
    one_write (Mean.frame Mean.originalLayout primitive 256 stage1.val)
  have words2 := Mean.words Mean.originalLayout primitive 256 stage1.val (Nat.le_refl _) words1
  let stage3 := AddEpsilon.run AddEpsilon.originalLayout primitive 256 stage2.val
  have trace3 : Trace (SinkPreparation.model rest) bounds
      (AddEpsilon.code AddEpsilon.originalLayout 256).surfaceBody stage2.val stage3.val :=
    ⟨stage3.property, AddEpsilon.safe AddEpsilon.originalLayout primitive 256 stage2.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f3 : Frames [(AddEpsilon.originalLayout.result,256)] stage2.val stage3.val :=
    one_write (AddEpsilon.frame AddEpsilon.originalLayout primitive 256 stage2.val)
  have words3 := AddEpsilon.words AddEpsilon.originalLayout primitive 256 stage2.val (Nat.le_refl _) words2
  let stage4 := ReciprocalRoot.run ReciprocalRoot.originalLayout primitive 256 stage3.val
  have trace4 : Trace (SinkPreparation.model rest) bounds
      (ReciprocalRoot.code ReciprocalRoot.originalLayout 256).surfaceBody stage3.val stage4.val :=
    ⟨stage4.property, ReciprocalRoot.safe ReciprocalRoot.originalLayout primitive 256 stage3.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f4 : Frames [(ReciprocalRoot.originalLayout.result,256)] stage3.val stage4.val :=
    one_write (ReciprocalRoot.frame ReciprocalRoot.originalLayout primitive 256 stage3.val)
  have words4 := ReciprocalRoot.words ReciprocalRoot.originalLayout primitive 256 stage3.val (Nat.le_refl _) words3
  have widened := retain_words (f1.append (f2.append (f3.append f4))) (by decide) words0
  let stage5 := Normalize.run Normalize.originalLayout primitive 65536 stage4.val
  have trace5 : Trace (SinkPreparation.model rest) bounds
      (Normalize.code Normalize.originalLayout 65536).surfaceBody stage4.val stage5.val :=
    ⟨stage5.property, Normalize.safe Normalize.originalLayout primitive 65536 stage4.val bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f5 : Frames [(Normalize.originalLayout.result,65536)] stage4.val stage5.val :=
    one_write (Normalize.frame Normalize.originalLayout primitive 65536 stage4.val)
  have words5 := Normalize.words Normalize.originalLayout primitive 65536 stage4.val (Nat.le_refl _) widened words4
  have scaleCoefficients := retain_words
    (f0.append (f1.append (f2.append (f3.append (f4.append f5))))) (by decide) coefficients
  let stage6 := Scale.run Scale.originalLayout primitive 65536 stage5.val
  have trace6 : Trace (SinkPreparation.model rest) bounds
      (Scale.code Scale.originalLayout 65536).surfaceBody stage5.val stage6.val :=
    ⟨stage6.property, Scale.safe Scale.originalLayout primitive 65536 stage5.val bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f6 : Frames [(Scale.originalLayout.result,65536)] stage5.val stage6.val :=
    one_write (Scale.frame Scale.originalLayout primitive 65536 stage5.val)
  have words6 := Scale.words Scale.originalLayout primitive 65536 stage5.val (Nat.le_refl _) scaleCoefficients words5
  refine ⟨stage6.val, ?_, words6, ?_⟩
  · rw [original_source]
    exact trace0.concat (trace1.concat (trace2.concat
      (trace3.concat (trace4.concat (trace5.concat trace6)))))
  · exact f0.append (f1.append (f2.append (f3.append (f4.append (f5.append f6)))))

#axiomsClean original_normalizes

def candidateWrites : List (RegionName × Nat) :=
  [("candidate_vto_copy_18",65536), ("candidate_vpow_1",65536), ("candidate_vmean",256), ("candidate_vadd_2",256), ("candidate_vrsqrt",256), ("candidate_vmul_8",65536), ("candidate_vmul_9",65536)]

private theorem candidate_source :
    (Kernels.candidate.surfaceBody.drop 98).take 36 =
      (Widen.code Widen.candidateLayout 65536).surfaceBody ++
      ((Square.code Square.candidateLayout 65536).surfaceBody ++
      ((Mean.code Mean.candidateLayout 256).surfaceBody ++
      ((AddEpsilon.code AddEpsilon.candidateLayout 256).surfaceBody ++
      ((ReciprocalRoot.code ReciprocalRoot.candidateLayout 256).surfaceBody ++
      ((Normalize.code Normalize.candidateLayout 65536).surfaceBody ++
      ((Scale.code Scale.candidateLayout 65536).surfaceBody)))))) := rfl

attribute [local irreducible] Widen.run Square.run Mean.run AddEpsilon.run
  ReciprocalRoot.run Normalize.run Scale.run in
theorem candidate_normalizes (rest : Algebra Word) (s : State Word)
    (product : MemoryAs s "candidate_vmm" 65536 (fun _ => bf sixteen16))
    (coefficients : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 98).take 36) s t ∧
      MemoryAs t "candidate_vmul_9" 65536 (fun _ => fp one32) ∧ Frames candidateWrites s t := by
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let stage0 := Widen.run Widen.candidateLayout primitive 65536 s
  have trace0 : Trace (SinkPreparation.model rest) bounds
      (Widen.code Widen.candidateLayout 65536).surfaceBody s stage0.val :=
    ⟨stage0.property, Widen.safe Widen.candidateLayout primitive 65536 s bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f0 : Frames [(Widen.candidateLayout.result,65536)] s stage0.val :=
    one_write (Widen.frame Widen.candidateLayout primitive 65536 s)
  have words0 := Widen.words Widen.candidateLayout primitive 65536 s (Nat.le_refl _) product
  let stage1 := Square.run Square.candidateLayout primitive 65536 stage0.val
  have trace1 : Trace (SinkPreparation.model rest) bounds
      (Square.code Square.candidateLayout 65536).surfaceBody stage0.val stage1.val :=
    ⟨stage1.property, Square.safe Square.candidateLayout primitive 65536 stage0.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f1 : Frames [(Square.candidateLayout.result,65536)] stage0.val stage1.val :=
    one_write (Square.frame Square.candidateLayout primitive 65536 stage0.val)
  have words1 := Square.words Square.candidateLayout primitive 65536 stage0.val (Nat.le_refl _) words0
  let stage2 := Mean.run Mean.candidateLayout primitive 256 stage1.val
  have trace2 : Trace (SinkPreparation.model rest) bounds
      (Mean.code Mean.candidateLayout 256).surfaceBody stage1.val stage2.val :=
    ⟨stage2.property, Mean.safe Mean.candidateLayout primitive 256 stage1.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f2 : Frames [(Mean.candidateLayout.result,256)] stage1.val stage2.val :=
    one_write (Mean.frame Mean.candidateLayout primitive 256 stage1.val)
  have words2 := Mean.words Mean.candidateLayout primitive 256 stage1.val (Nat.le_refl _) words1
  let stage3 := AddEpsilon.run AddEpsilon.candidateLayout primitive 256 stage2.val
  have trace3 : Trace (SinkPreparation.model rest) bounds
      (AddEpsilon.code AddEpsilon.candidateLayout 256).surfaceBody stage2.val stage3.val :=
    ⟨stage3.property, AddEpsilon.safe AddEpsilon.candidateLayout primitive 256 stage2.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f3 : Frames [(AddEpsilon.candidateLayout.result,256)] stage2.val stage3.val :=
    one_write (AddEpsilon.frame AddEpsilon.candidateLayout primitive 256 stage2.val)
  have words3 := AddEpsilon.words AddEpsilon.candidateLayout primitive 256 stage2.val (Nat.le_refl _) words2
  let stage4 := ReciprocalRoot.run ReciprocalRoot.candidateLayout primitive 256 stage3.val
  have trace4 : Trace (SinkPreparation.model rest) bounds
      (ReciprocalRoot.code ReciprocalRoot.candidateLayout 256).surfaceBody stage3.val stage4.val :=
    ⟨stage4.property, ReciprocalRoot.safe ReciprocalRoot.candidateLayout primitive 256 stage3.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f4 : Frames [(ReciprocalRoot.candidateLayout.result,256)] stage3.val stage4.val :=
    one_write (ReciprocalRoot.frame ReciprocalRoot.candidateLayout primitive 256 stage3.val)
  have words4 := ReciprocalRoot.words ReciprocalRoot.candidateLayout primitive 256 stage3.val (Nat.le_refl _) words3
  have widened := retain_words (f1.append (f2.append (f3.append f4))) (by decide) words0
  let stage5 := Normalize.run Normalize.candidateLayout primitive 65536 stage4.val
  have trace5 : Trace (SinkPreparation.model rest) bounds
      (Normalize.code Normalize.candidateLayout 65536).surfaceBody stage4.val stage5.val :=
    ⟨stage5.property, Normalize.safe Normalize.candidateLayout primitive 65536 stage4.val bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f5 : Frames [(Normalize.candidateLayout.result,65536)] stage4.val stage5.val :=
    one_write (Normalize.frame Normalize.candidateLayout primitive 65536 stage4.val)
  have words5 := Normalize.words Normalize.candidateLayout primitive 65536 stage4.val (Nat.le_refl _) widened words4
  have scaleCoefficients := retain_words
    (f0.append (f1.append (f2.append (f3.append (f4.append f5))))) (by decide) coefficients
  let stage6 := Scale.run Scale.candidateLayout primitive 65536 stage5.val
  have trace6 : Trace (SinkPreparation.model rest) bounds
      (Scale.code Scale.candidateLayout 65536).surfaceBody stage5.val stage6.val :=
    ⟨stage6.property, Scale.safe Scale.candidateLayout primitive 65536 stage5.val bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have f6 : Frames [(Scale.candidateLayout.result,65536)] stage5.val stage6.val :=
    one_write (Scale.frame Scale.candidateLayout primitive 65536 stage5.val)
  have words6 := Scale.words Scale.candidateLayout primitive 65536 stage5.val (Nat.le_refl _) scaleCoefficients words5
  refine ⟨stage6.val, ?_, words6, ?_⟩
  · rw [candidate_source]
    exact trace0.concat (trace1.concat (trace2.concat
      (trace3.concat (trace4.concat (trace5.concat trace6)))))
  · exact f0.append (f1.append (f2.append (f3.append (f4.append (f5.append f6)))))

#axiomsClean candidate_normalizes

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedQuery
