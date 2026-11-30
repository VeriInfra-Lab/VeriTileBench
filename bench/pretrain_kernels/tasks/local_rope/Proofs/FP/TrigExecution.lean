import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer8
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer9
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer10
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer11
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer12
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer13
namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult FrameOriginal FrameCandidate)
noncomputable section

def trigOriginalCode :=
  original8.surfaceBody ++
  original9.surfaceBody ++
  original10.surfaceBody ++
  original11.surfaceBody ++
  original12.surfaceBody ++
  original13.surfaceBody

def trigCandidateCode :=
  candidate7.surfaceBody ++
  candidate8.surfaceBody ++
  candidate9.surfaceBody ++
  candidate10.surfaceBody ++
  candidate11.surfaceBody ++
  candidate12.surfaceBody

def trigInput : RegionPair := ⟨"vcat_1","candidate_vcat",16384⟩

def trigRegions : List RegionPair := [
  ⟨"vcos","candidate_vcos",16384⟩,
  ⟨"vmul_3","candidate_vmul_3",16384⟩,
  ⟨"vsin","candidate_vsin",16384⟩,
  ⟨"vmul_4","candidate_vmul_4",16384⟩,
  ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩,
  ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩]

structure TrigExecution (rest : Algebra Word) (b : RegionName → Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b trigOriginalCode s x
  candidateTrace : Trace (model rest) b trigCandidateCode t y
  cos : (⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ : RegionPair).ReadsAgree x y
  sin : (⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ : RegionPair).ReadsAgree x y
  originalFrame : FrameOriginal trigRegions s x
  candidateFrame : FrameCandidate trigRegions t y

theorem paired_trig (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (capOriginal : ∀ p ∈ trigInput::trigRegions, 16384≤b p.original)
    (capCandidate : ∀ p ∈ trigInput::trigRegions, 16384≤b p.candidate)
    (phase : trigInput.ReadsAgree s t) :
    ∃ x y, TrigExecution rest b s t x y := by
  obtain ⟨s8,t8,tr8⟩ := paired8 rest b s t
    (capOriginal ⟨"vcat_1","candidate_vcat",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vcat_1","candidate_vcat",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vcos","candidate_vcos",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vcos","candidate_vcos",16384⟩ (by simp [trigRegions])) phase
  obtain ⟨s9,t9,tr9⟩ := paired9 rest b s8 t8
    (capOriginal ⟨"vcos","candidate_vcos",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vcos","candidate_vcos",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [trigRegions])) tr8.sameResult
  have carry10 : (⟨"vcat_1","candidate_vcat",16384⟩ : RegionPair).ReadsAgree s9 t9 := by
    intro j hj
    rw [tr9.originalFrame "vcat_1" j (Or.inl (by decide)),
      tr8.originalFrame "vcat_1" j (Or.inl (by decide)),
      tr9.candidateFrame "candidate_vcat" j (Or.inl (by decide)),
      tr8.candidateFrame "candidate_vcat" j (Or.inl (by decide))]
    exact phase j hj
  obtain ⟨s10,t10,tr10⟩ := paired10 rest b s9 t9
    (capOriginal ⟨"vcat_1","candidate_vcat",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vcat_1","candidate_vcat",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vsin","candidate_vsin",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vsin","candidate_vsin",16384⟩ (by simp [trigRegions])) carry10
  obtain ⟨s11,t11,tr11⟩ := paired11 rest b s10 t10
    (capOriginal ⟨"vsin","candidate_vsin",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vsin","candidate_vsin",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [trigRegions])) tr10.sameResult
  have carry12 : (⟨"vmul_3","candidate_vmul_3",16384⟩ : RegionPair).ReadsAgree s11 t11 := by
    intro j hj
    rw [tr11.originalFrame "vmul_3" j (Or.inl (by decide)),
      tr10.originalFrame "vmul_3" j (Or.inl (by decide)),
      tr11.candidateFrame "candidate_vmul_3" j (Or.inl (by decide)),
      tr10.candidateFrame "candidate_vmul_3" j (Or.inl (by decide))]
    exact tr9.sameResult j hj
  obtain ⟨s12,t12,tr12⟩ := paired12 rest b s11 t11
    (capOriginal ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [trigRegions])) carry12
  have carry13 : (⟨"vmul_4","candidate_vmul_4",16384⟩ : RegionPair).ReadsAgree s12 t12 := by
    intro j hj
    rw [tr12.originalFrame "vmul_4" j (Or.inl (by decide)),
      tr12.candidateFrame "candidate_vmul_4" j (Or.inl (by decide))]
    exact tr11.sameResult j hj
  obtain ⟨s13,t13,tr13⟩ := paired13 rest b s12 t12
    (capOriginal ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [trigInput,trigRegions]))
    (capCandidate ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [trigInput,trigRegions]))
    (capOriginal ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [trigRegions]))
    (capCandidate ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [trigRegions])) carry13
  refine ⟨s13,t13,?_,?_,?_,tr13.sameResult,?_,?_⟩
  · exact tr8.originalTrace.concat (tr9.originalTrace.concat (tr10.originalTrace.concat (tr11.originalTrace.concat (tr12.originalTrace.concat (tr13.originalTrace)))))
  · exact tr8.candidateTrace.concat (tr9.candidateTrace.concat (tr10.candidateTrace.concat (tr11.candidateTrace.concat (tr12.candidateTrace.concat (tr13.candidateTrace)))))
  · intro j hj
    rw [tr13.originalFrame "vto_copy_3" j (Or.inl (by decide)),
      tr13.candidateFrame "candidate_vto_copy_2" j (Or.inl (by decide))]
    exact tr12.sameResult j hj
  · intro r j outside
    rw [tr13.originalFrame r j (outside _ (by simp [trigRegions])),
      tr12.originalFrame r j (outside _ (by simp [trigRegions])),
      tr11.originalFrame r j (outside _ (by simp [trigRegions])),
      tr10.originalFrame r j (outside _ (by simp [trigRegions])),
      tr9.originalFrame r j (outside _ (by simp [trigRegions])),
      tr8.originalFrame r j (outside _ (by simp [trigRegions]))]
  · intro r j outside
    rw [tr13.candidateFrame r j (outside _ (by simp [trigRegions])),
      tr12.candidateFrame r j (outside _ (by simp [trigRegions])),
      tr11.candidateFrame r j (outside _ (by simp [trigRegions])),
      tr10.candidateFrame r j (outside _ (by simp [trigRegions])),
      tr9.candidateFrame r j (outside _ (by simp [trigRegions])),
      tr8.candidateFrame r j (outside _ (by simp [trigRegions]))]


#axiomsClean paired_trig
end
end VeriTile.Triton.FP.RopeLayout.Forward
