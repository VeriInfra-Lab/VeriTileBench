import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.FrequencyValues
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PhasePair
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model castPosition)
open VeriTile.Triton.FP.RopeLayout.Forward (powerRest trueFrequency positiveFinite_elim)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def selected (rest : Algebra Word) := literalProfile (powerRest rest)

def startup0 (i : Fin 4) := castPosition (i.val*2)
def startup1 (i : Fin 4) := exponentWord i
def startup2 (i : Fin 4) := powerWord i
def startup3 (i : Fin 4) :=
  store32 (FP.div .ieeeValue (castPosition 1).f32 (startup2 i).f32)
def startup4 (i : Fin 4) := trueFrequency (startup2 i)

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem frequency_step0 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (writeA : 4≤bounds "vto_copy") (writeB : 4≤bounds "candidate_vto_copy")
    : ∃ x y, StageResult (model (selected rest)) bounds original0.surfaceBody candidate0.surfaceBody
        ⟨"vto_copy","candidate_vto_copy",4⟩ s t x y ∧
      (∀ i : Fin 4, x.mem "vto_copy" i.val=Cell.mk .real (startup0 i)) := by
  let base := selected rest
  let x := runOriginal0 base 4 s
  let y := runCandidate0 base 4 t
  have refTrace : Trace (model base) bounds original0.surfaceBody s x.val := by
    rw [← widthOriginal0_exact]
    exact ⟨x.property,safeOriginal0 base 4 s bounds writeA⟩
  have newTrace : Trace (model base) bounds candidate0.surfaceBody t y.val := by
    rw [← widthCandidate0_exact]
    exact ⟨y.property,safeCandidate0 base 4 t bounds writeB⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,frameOriginal0 base 4 s,frameCandidate0 base 4 t⟩,?_⟩
  · intro i inside
    exact balanced0 base 4 s t (Nat.le_refl _) ⟨i,inside⟩
  · intro i
    change (runOriginal0 base 4 s).val.mem "vto_copy" i.val = _
    exact original_frequency0_at base 4 s i

#axiomsClean frequency_step0

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem frequency_step1 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (readA : 4≤bounds "vto_copy") (readB : 4≤bounds "candidate_vto_copy")
    (writeA : 4≤bounds "vdiv") (writeB : 4≤bounds "candidate_vdiv")
    (carry : ∀ i : Fin 4, s.mem "vto_copy" i.val = Cell.mk .real (startup0 i))
    (paired : ∀ i, i<4 → s.mem "vto_copy" i=t.mem "candidate_vto_copy" i)
    : ∃ x y, StageResult (model (selected rest)) bounds original1.surfaceBody candidate1.surfaceBody
        ⟨"vdiv","candidate_vdiv",4⟩ s t x y ∧
      (∀ i : Fin 4, x.mem "vdiv" i.val=Cell.mk .real (startup1 i)) := by
  let base := selected rest
  let x := runOriginal1 base 4 s
  let y := runCandidate1 base 4 t
  have refTrace : Trace (model base) bounds original1.surfaceBody s x.val := by
    rw [← widthOriginal1_exact]
    exact ⟨x.property,safeOriginal1 base 4 s bounds readA (by decide) writeA⟩
  have newTrace : Trace (model base) bounds candidate1.surfaceBody t y.val := by
    rw [← widthCandidate1_exact]
    exact ⟨y.property,safeCandidate1 base 4 t bounds readB (by decide) writeB⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,frameOriginal1 base 4 s,frameCandidate1 base 4 t⟩,?_⟩
  · intro i inside
    exact balanced1 base 4 s t (Nat.le_refl _) paired ⟨i,inside⟩
  · intro i
    change (runOriginal1 (literalProfile (powerRest rest)) 4 s).val.mem "vdiv" i.val = _
    rw [original_frequency1_at,carry i]
    exact congrArg (Cell.mk .real) (exact_exponent i)

#axiomsClean frequency_step1

attribute [local irreducible] runOriginal2 runCandidate2 in
theorem frequency_step2 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (readA : 4≤bounds "vdiv") (readB : 4≤bounds "candidate_vdiv")
    (writeA : 4≤bounds "vpow_1") (writeB : 4≤bounds "candidate_vpow_1")
    (carry : ∀ i : Fin 4, s.mem "vdiv" i.val = Cell.mk .real (startup1 i))
    (paired : ∀ i, i<4 → s.mem "vdiv" i=t.mem "candidate_vdiv" i)
    : ∃ x y, StageResult (model (selected rest)) bounds original2.surfaceBody candidate2.surfaceBody
        ⟨"vpow_1","candidate_vpow_1",4⟩ s t x y ∧
      (∀ i : Fin 4, x.mem "vpow_1" i.val=Cell.mk .real (startup2 i)) := by
  let base := selected rest
  let x := runOriginal2 base 4 s
  let y := runCandidate2 base 4 t
  have refTrace : Trace (model base) bounds original2.surfaceBody s x.val := by
    rw [← widthOriginal2_exact]
    exact ⟨x.property,safeOriginal2 base 4 s bounds readA (by decide) writeA⟩
  have newTrace : Trace (model base) bounds candidate2.surfaceBody t y.val := by
    rw [← widthCandidate2_exact]
    exact ⟨y.property,safeCandidate2 base 4 t bounds readB (by decide) writeB⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,frameOriginal2 base 4 s,frameCandidate2 base 4 t⟩,?_⟩
  · intro i inside
    exact balanced2 base 4 s t (Nat.le_refl _) paired ⟨i,inside⟩
  · intro i
    change (runOriginal2 (literalProfile (powerRest rest)) 4 s).val.mem "vpow_1" i.val = _
    rw [original_frequency2_at,carry i]
    change Cell.mk .real ((powerRest rest).binary (some .fp32) .real .pow (castPosition 10000) (exponentWord i)) = _
    rw [power_at_source_exponent]
    rfl

#axiomsClean frequency_step2

attribute [local irreducible] runOriginal3 runCandidate3 in
theorem frequency_step3 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (readA : 4≤bounds "vpow_1") (readB : 4≤bounds "candidate_vpow_1")
    (writeA : 4≤bounds "vreciprocal") (writeB : 4≤bounds "candidate_vreciprocal")
    (carry : ∀ i : Fin 4, s.mem "vpow_1" i.val = Cell.mk .real (startup2 i))
    (paired : ∀ i, i<4 → s.mem "vpow_1" i=t.mem "candidate_vpow_1" i)
    : ∃ x y, StageResult (model (selected rest)) bounds original3.surfaceBody candidate3.surfaceBody
        ⟨"vreciprocal","candidate_vreciprocal",4⟩ s t x y ∧
      (∀ i : Fin 4, x.mem "vreciprocal" i.val=Cell.mk .real (startup3 i)) := by
  let base := selected rest
  let x := runOriginal3 base 4 s
  let y := runCandidate3 base 4 t
  have refTrace : Trace (model base) bounds original3.surfaceBody s x.val := by
    rw [← widthOriginal3_exact]
    exact ⟨x.property,safeOriginal3 base 4 s bounds readA (by decide) writeA⟩
  have newTrace : Trace (model base) bounds candidate3.surfaceBody t y.val := by
    rw [← widthCandidate3_exact]
    exact ⟨y.property,safeCandidate3 base 4 t bounds readB (by decide) writeB⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,frameOriginal3 base 4 s,frameCandidate3 base 4 t⟩,?_⟩
  · intro i inside
    exact balanced3 base 4 s t (Nat.le_refl _) paired ⟨i,inside⟩
  · intro i
    change (runOriginal3 (literalProfile (powerRest rest)) 4 s).val.mem "vreciprocal" i.val = _
    rw [original_frequency3_at,carry i]
    rfl

#axiomsClean frequency_step3

attribute [local irreducible] runOriginal4 runCandidate4 in
theorem frequency_step4 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (readA : 4≤bounds "vreciprocal") (readB : 4≤bounds "candidate_vreciprocal")
    (writeA : 4≤bounds "vmul") (writeB : 4≤bounds "candidate_vmul")
    (carry : ∀ i : Fin 4, s.mem "vreciprocal" i.val = Cell.mk .real (startup3 i))
    (paired : ∀ i, i<4 → s.mem "vreciprocal" i=t.mem "candidate_vreciprocal" i)
    : ∃ x y, StageResult (model (selected rest)) bounds original4.surfaceBody candidate4.surfaceBody
        ⟨"vmul","candidate_vmul",4⟩ s t x y ∧
      (∀ i : Fin 4, x.mem "vmul" i.val=Cell.mk .real (startup4 i)) := by
  let base := selected rest
  let x := runOriginal4 base 4 s
  let y := runCandidate4 base 4 t
  have refTrace : Trace (model base) bounds original4.surfaceBody s x.val := by
    rw [← widthOriginal4_exact]
    exact ⟨x.property,safeOriginal4 base 4 s bounds readA (by decide) writeA⟩
  have newTrace : Trace (model base) bounds candidate4.surfaceBody t y.val := by
    rw [← widthCandidate4_exact]
    exact ⟨y.property,safeCandidate4 base 4 t bounds readB (by decide) writeB⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,frameOriginal4 base 4 s,frameCandidate4 base 4 t⟩,?_⟩
  · intro i inside
    exact balanced4 base 4 s t (Nat.le_refl _) paired ⟨i,inside⟩
  · intro i
    change (runOriginal4 (literalProfile (powerRest rest)) 4 s).val.mem "vmul" i.val = _
    rw [original_frequency4_at,carry i]
    rfl

#axiomsClean frequency_step4

def frequencyOriginalCode :=
  original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++ original4.surfaceBody

def frequencyCandidateCode :=
  candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody ++ candidate4.surfaceBody

def frequencyRegions : List RegionPair := [
  ⟨"vto_copy","candidate_vto_copy",4⟩, ⟨"vdiv","candidate_vdiv",4⟩,
  ⟨"vpow_1","candidate_vpow_1",4⟩, ⟨"vreciprocal","candidate_vreciprocal",4⟩,
  ⟨"vmul","candidate_vmul",4⟩]

structure FrequencyExecution (rest : Algebra Word) (b : RegionName → Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model (selected rest)) b frequencyOriginalCode s x
  candidateTrace : Trace (model (selected rest)) b frequencyCandidateCode t y
  same : frequencyCompatible x y
  originalFrame : VeriTile.Triton.FP.FA4NativeNorm.FrameOriginal frequencyRegions s x
  candidateFrame : VeriTile.Triton.FP.FA4NativeNorm.FrameCandidate frequencyRegions t y

theorem paired_frequencies (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (originalCap : ∀ p ∈ frequencyRegions, 4≤bounds p.original)
    (candidateCap : ∀ p ∈ frequencyRegions, 4≤bounds p.candidate) :
    ∃ x y, FrequencyExecution rest bounds s t x y := by
  obtain ⟨s0,t0,st0,value0⟩ := frequency_step0 rest bounds s t
    (originalCap ⟨"vto_copy","candidate_vto_copy",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vto_copy","candidate_vto_copy",4⟩ (by simp [frequencyRegions]))
  obtain ⟨s1,t1,st1,value1⟩ := frequency_step1 rest bounds s0 t0
    (originalCap ⟨"vto_copy","candidate_vto_copy",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vto_copy","candidate_vto_copy",4⟩ (by simp [frequencyRegions])) (originalCap ⟨"vdiv","candidate_vdiv",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vdiv","candidate_vdiv",4⟩ (by simp [frequencyRegions])) value0 st0.sameResult
  obtain ⟨s2,t2,st2,value2⟩ := frequency_step2 rest bounds s1 t1
    (originalCap ⟨"vdiv","candidate_vdiv",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vdiv","candidate_vdiv",4⟩ (by simp [frequencyRegions])) (originalCap ⟨"vpow_1","candidate_vpow_1",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vpow_1","candidate_vpow_1",4⟩ (by simp [frequencyRegions])) value1 st1.sameResult
  obtain ⟨s3,t3,st3,value3⟩ := frequency_step3 rest bounds s2 t2
    (originalCap ⟨"vpow_1","candidate_vpow_1",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vpow_1","candidate_vpow_1",4⟩ (by simp [frequencyRegions])) (originalCap ⟨"vreciprocal","candidate_vreciprocal",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vreciprocal","candidate_vreciprocal",4⟩ (by simp [frequencyRegions])) value2 st2.sameResult
  obtain ⟨s4,t4,st4,value4⟩ := frequency_step4 rest bounds s3 t3
    (originalCap ⟨"vreciprocal","candidate_vreciprocal",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vreciprocal","candidate_vreciprocal",4⟩ (by simp [frequencyRegions])) (originalCap ⟨"vmul","candidate_vmul",4⟩ (by simp [frequencyRegions])) (candidateCap ⟨"vmul","candidate_vmul",4⟩ (by simp [frequencyRegions])) value3 st3.sameResult
  refine ⟨s4,t4, ?_,?_,?_,?_,?_⟩
  · exact st0.originalTrace.concat (st1.originalTrace.concat
      (st2.originalTrace.concat (st3.originalTrace.concat st4.originalTrace)))
  · exact st0.candidateTrace.concat (st1.candidateTrace.concat
      (st2.candidateTrace.concat (st3.candidateTrace.concat st4.candidateTrace)))
  · intro i
    refine ⟨st4.sameResult i.val i.isLt,?_⟩
    rw [value4 i]
    exact positiveFinite_elim _ (frequency_positive i)
  · intro r i outside
    rw [st4.originalFrame r i (outside _ (by simp [frequencyRegions])),
      st3.originalFrame r i (outside _ (by simp [frequencyRegions])),
      st2.originalFrame r i (outside _ (by simp [frequencyRegions])),
      st1.originalFrame r i (outside _ (by simp [frequencyRegions])),
      st0.originalFrame r i (outside _ (by simp [frequencyRegions]))]
  · intro r i outside
    rw [st4.candidateFrame r i (outside _ (by simp [frequencyRegions])),
      st3.candidateFrame r i (outside _ (by simp [frequencyRegions])),
      st2.candidateFrame r i (outside _ (by simp [frequencyRegions])),
      st1.candidateFrame r i (outside _ (by simp [frequencyRegions])),
      st0.candidateFrame r i (outside _ (by simp [frequencyRegions]))]


#axiomsClean paired_frequencies
end
end VeriTile.Triton.FP.MLARotary.Prefix
