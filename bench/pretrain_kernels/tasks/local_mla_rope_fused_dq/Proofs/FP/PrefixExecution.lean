import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.FrequencyExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.TrigExecution
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 11000000

def originalAddressRegions : List RegionName :=
  ["vto_copy_4","vbmm","vcat_2"]

def candidateAddressRegions : List RegionName :=
  ["candidate_vmul_1","candidate_vcat"]

def originalWrites : List RegionName :=
  originalTrigRegions ++ originalAddressRegions ++ frequencyRegions.map RegionPair.original

def candidateWrites : List RegionName :=
  candidateTrigRegions ++ candidateAddressRegions ++ frequencyRegions.map RegionPair.candidate

structure PrefixBounds (b : RegionName→Nat) : Prop where
  originalFrequency : ∀ p ∈ frequencyRegions, 4≤b p.original
  candidateFrequency : ∀ p ∈ frequencyRegions, 4≤b p.candidate
  positions : 128≤b "vto_copy_4"
  oldProducts : 512≤b "vbmm"
  newProducts : 512≤b "candidate_vmul_1"
  oldTrig : ∀ r : RegionName, r∈("vcat_2":RegionName)::originalTrigRegions → 1024≤b r
  newTrig : ∀ r : RegionName, r∈("candidate_vcat":RegionName)::candidateTrigRegions → 1024≤b r

structure PrefixExecution (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word) : Prop where
  originalTrace : Trace (model (selected rest)) b prefixOriginal s x
  candidateTrace : Trace (model (selected rest)) b prefixCandidate s y
  cos : cosineWords.ReadsAgree x y
  sin : sineWords.ReadsAgree x y
  originalFrame : ∀ r i, r∉originalWrites → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, r∉candidateWrites → y.mem r i=s.mem r i

theorem execute_prefix (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (fit : PrefixBounds b) :
    ∃ x y, PrefixExecution rest b s x y := by
  obtain ⟨a,a',frequency⟩ := paired_frequencies rest b s s fit.originalFrequency fit.candidateFrequency
  have referenceFreq := fit.originalFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  have candidateFreq := fit.candidateFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  obtain ⟨p,p',phase⟩ := paired_angles (selected rest) b a a'
    referenceFreq fit.positions fit.oldProducts candidateFreq fit.newProducts
    (fit.oldTrig _ (by decide)) (fit.newTrig _ (by decide)) frequency.same
  have phaseEqual : sourceAngles.ReadsAgree p p' := fun i hi=>phase.angle ⟨i,hi⟩
  have repeated : sourceProducts p' := phase.candidateAngle
  obtain ⟨x,y,trig⟩ := paired_trig (selected rest) b p p' fit.oldTrig fit.newTrig fit.newProducts phaseEqual repeated
  refine ⟨x,y,?_,?_,trig.cos,trig.sin,?_,?_⟩
  · simpa only [prefixOriginal,frequencyOriginalCode,originalPhaseCode,trigOriginalCode,List.append_assoc]
      using frequency.originalTrace.concat (phase.originalTrace.concat trig.originalTrace)
  · simpa only [prefixCandidate,frequencyCandidateCode,candidatePhaseCode,trigCandidateCode,List.append_assoc]
      using frequency.candidateTrace.concat (phase.candidateTrace.concat trig.candidateTrace)
  · intro r i outside
    have novel : r∉originalTrigRegions := fun h=>outside (by simp [originalWrites,h])
    have addr : r∉originalAddressRegions := fun h=>outside (by simp [originalWrites,h])
    have prevents (p : RegionName) (member : p∈originalAddressRegions) : r≠p := by rintro rfl; exact addr member
    rw [trig.originalFrame r i novel,phase.originalFrame r i (Or.inl (prevents _ (by decide)))
      (Or.inl (prevents _ (by decide))) (Or.inl (prevents _ (by decide)))]
    apply frequency.originalFrame
    intro k member
    left
    rintro rfl
    have found : k.original ∈ frequencyRegions.map RegionPair.original := List.mem_map.mpr ⟨k,member,rfl⟩
    exact outside (by simp [originalWrites,found])
  · intro r i outside
    have novel : r∉candidateTrigRegions := fun h=>outside (by simp [candidateWrites,h])
    have addr : r∉candidateAddressRegions := fun h=>outside (by simp [candidateWrites,h])
    have prevents (p : RegionName) (member : p∈candidateAddressRegions) : r≠p := by rintro rfl; exact addr member
    rw [trig.candidateFrame r i novel,phase.candidateFrame r i (Or.inl (prevents _ (by decide)))
      (Or.inl (prevents _ (by decide)))]
    apply frequency.candidateFrame
    intro k member
    left
    rintro rfl
    have found : k.candidate ∈ frequencyRegions.map RegionPair.candidate := List.mem_map.mpr ⟨k,member,rfl⟩
    exact outside (by simp [candidateWrites,found])

#axiomsClean execute_prefix
end
end VeriTile.Triton.FP.MLARotary.Prefix
