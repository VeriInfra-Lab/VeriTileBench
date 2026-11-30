import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Execution
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds Exterior frequencyOriginalCode frequencyCandidateCode
  originalPhaseCode candidatePhaseCode trigOriginalCode trigCandidateCode
  frequencyRegions trigInput trigRegions paired_frequencies paired_angles paired_trig selected)

noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

private theorem split_original : VeriTile.Bench.PretrainKernels.local_rope_dx.Kernels.original.surfaceBody =
      frequencyOriginalCode ++ originalPhaseCode ++ trigOriginalCode ++ tailOriginalCode := rfl

private theorem split_candidate : VeriTile.Bench.PretrainKernels.local_rope_dx.Kernels.candidate.surfaceBody =
      frequencyCandidateCode ++ candidatePhaseCode ++ trigCandidateCode ++ tailCandidateCode := rfl

abbrev PairModel (rest : Algebra Word) := model (selected rest)

structure Execution (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word) : Prop where
  originalTrace : Trace (PairModel rest) b VeriTile.Bench.PretrainKernels.local_rope_dx.Kernels.original.surfaceBody s x
  candidateTrace : Trace (PairModel rest) b VeriTile.Bench.PretrainKernels.local_rope_dx.Kernels.candidate.surfaceBody s y
  same : ∀ j, j<524288 → x.mem "out" j=y.mem "out" j
  originalFrame : ∀ r j, Exterior originalWrites r j → x.mem r j=s.mem r j
  candidateFrame : ∀ r j, Exterior candidateWrites r j → y.mem r j=s.mem r j

theorem execute (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (bounded : needs.Fits b) :
    ∃ x y, Execution rest b s x y := by
  have originalFrequency : ∀ p ∈ frequencyRegions, 64≤b p.original := by
    intro p found
    simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with h | h | h | h | h <;> subst p <;> apply bounded (_, 64) <;> simp [needs]
  have candidateFrequency : ∀ p ∈ frequencyRegions, 64≤b p.candidate := by
    intro p found
    simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with h | h | h | h | h <;> subst p <;> apply bounded (_, 64) <;> simp [needs]
  have originalTrig : ∀ p ∈ trigInput::trigRegions, 16384≤b p.original := by
    intro p found
    simp only [trigInput,trigRegions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with h | h | h | h | h | h | h <;> subst p <;> apply bounded (_, 16384) <;> simp [needs]
  have candidateTrig : ∀ p ∈ trigInput::trigRegions, 16384≤b p.candidate := by
    intro p found
    simp only [trigInput,trigRegions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with h | h | h | h | h | h | h <;> subst p <;> apply bounded (_, 16384) <;> simp [needs]

  obtain ⟨a,b',freq⟩ := paired_frequencies rest b s s originalFrequency candidateFrequency
  obtain ⟨c,d,phase⟩ := paired_angles (selected rest) b a b'
    (bounded ("vmul",64) (by simp [needs]))
    (bounded ("vto_copy_2",128) (by simp [needs]))
    (bounded ("vbmm",8192) (by simp [needs]))
    (bounded ("candidate_vmul",64) (by simp [needs]))
    (bounded ("candidate_vmul_1",8192) (by simp [needs]))
    (bounded ("vcat_1",16384) (by simp [needs]))
    (bounded ("candidate_vcat",16384) (by simp [needs])) freq.same
  obtain ⟨g,h,trig⟩ := paired_trig (selected rest) b c d originalTrig candidateTrig
    (fun j size => phase.angle ⟨j,size⟩)
  have inputs (j : Nat) (_ : j<524288) : g.mem "input0" j=h.mem "input0" j := by
    rw [trig.originalFrame "input0" j (by intro p hp; left; simp [trigRegions] at hp; rcases hp with h|h|h|h|h|h <;> subst p <;> decide),
      trig.candidateFrame "input0" j (by intro p hp; left; simp [trigRegions] at hp; rcases hp with h|h|h|h|h|h <;> subst p <;> decide),
      phase.originalFrame "input0" j (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      phase.candidateFrame "input0" j (Or.inl (by decide)) (Or.inl (by decide)),
      freq.originalFrame "input0" j (by intro p hp; left; simp [frequencyRegions] at hp; rcases hp with h|h|h|h|h <;> subst p <;> decide),
      freq.candidateFrame "input0" j (by intro p hp; left; simp [frequencyRegions] at hp; rcases hp with h|h|h|h|h <;> subst p <;> decide)]
  obtain ⟨x,y,fin⟩ := tail (selected rest) b g h bounded inputs trig.cos trig.sin
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · rw [split_original]
    exact freq.originalTrace.concat (phase.originalTrace.concat (trig.originalTrace.concat fin.originalTrace))
  · rw [split_candidate]
    exact freq.candidateTrace.concat (phase.candidateTrace.concat (trig.candidateTrace.concat fin.candidateTrace))
  · intro j size
    simpa only [input_index _ size] using fin.same (inputCoordinates j)
  · intro r j outside
    rw [fin.originalFrame r j outside]
    rw [trig.originalFrame r j]
    · rw [phase.originalFrame r j
        (outside ("vto_copy_2",128) (by simp [originalWrites]))
        (outside ("vbmm",8192) (by simp [originalWrites]))
        (outside ("vcat_1",16384) (by simp [originalWrites]))]
      exact freq.originalFrame r j (by
        intro p hp
        simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h|h|h|h|h <;> subst p <;> apply outside (_,_) <;> simp [originalWrites])
    · intro p hp
      simp only [trigRegions,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h|h|h|h <;> subst p <;> apply outside (_,_) <;> simp [originalWrites]
  · intro r j outside
    rw [fin.candidateFrame r j outside]
    rw [trig.candidateFrame r j]
    · rw [phase.candidateFrame r j
        (outside ("candidate_vmul_1",8192) (by simp [candidateWrites]))
        (outside ("candidate_vcat",16384) (by simp [candidateWrites]))]
      exact freq.candidateFrame r j (by
        intro p hp
        simp only [frequencyRegions,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h|h|h|h|h <;> subst p <;> apply outside (_,_) <;> simp [candidateWrites])
    · intro p hp
      simp only [trigRegions,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h|h|h|h <;> subst p <;> apply outside (_,_) <;> simp [candidateWrites]

#axiomsClean execute
end
end VeriTile.Triton.FP.RopeLayout.Gradient
