import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixExecution
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def FrameOutside (regions : List (RegionName × Nat)) (r : RegionName) (i : Nat) : Prop :=
  ∀ p ∈ regions, r ≠ p.1 ∨ p.2 ≤ i

theorem FrameOutside.left {a b : List (RegionName × Nat)} {r : RegionName} {i : Nat}
    (h : FrameOutside (a++b) r i) : FrameOutside a r i :=
  fun p hp=>h p (List.mem_append_left _ hp)

theorem FrameOutside.right {a b : List (RegionName × Nat)} {r : RegionName} {i : Nat}
    (h : FrameOutside (a++b) r i) : FrameOutside b r i :=
  fun p hp=>h p (List.mem_append_right _ hp)

def originalTrigWrites : List (RegionName × Nat) := [(("vcos_1":RegionName),1024),(("vmul_5":RegionName),1024),(("vsin_1":RegionName),1024),(("vmul_6":RegionName),1024),(("vto_copy_5":RegionName),1024),(("vto_copy_6":RegionName),1024)]

def originalPrefixWrites : List (RegionName × Nat) :=
  originalTrigWrites ++ ([(("vto_copy_4":RegionName),128),(("vbmm":RegionName),512),(("vcat_2":RegionName),1024)] ++
    frequencyRegions.map (fun p=>(p.original,p.cells)))

attribute [local irreducible] runOriginal8 runOriginal9 runOriginal10 runOriginal11 runOriginal12 runOriginal13 in
theorem original_trig_frame (rest : Algebra Word) (s t : State Word)
    (ran : run (model rest) trigOriginalCode s=some t)
    (r : RegionName) (i : Nat) (outside : FrameOutside originalTrigWrites r i) :
    t.mem r i=s.mem r i := by
  let s8 := runOriginal8 rest 1024 s
  let s9 := runOriginal9 rest 1024 s8.val
  let s10 := runOriginal10 rest 1024 s9.val
  let s11 := runOriginal11 rest 1024 s10.val
  let s12 := runOriginal12 rest 1024 s11.val
  let s13 := runOriginal13 rest 1024 s12.val
  have direct : run (model rest) trigOriginalCode s=some s13.val := by
    simp only [trigOriginalCode,←widthOriginal8_exact,←widthOriginal9_exact,←widthOriginal10_exact,←widthOriginal11_exact,←widthOriginal12_exact,←widthOriginal13_exact,
      List.append_assoc,run_append,s8.property,s9.property,s10.property,s11.property,s12.property,s13.property,Option.bind_some]
  have eq : t=s13.val := Option.some.inj (ran.symm.trans direct)
  subst t
  rw [frameOriginal13 _ 1024 _ r i (outside ("vto_copy_6",1024) (by decide))]
  rw [frameOriginal12 _ 1024 _ r i (outside ("vto_copy_5",1024) (by decide))]
  rw [frameOriginal11 _ 1024 _ r i (outside ("vmul_6",1024) (by decide))]
  rw [frameOriginal10 _ 1024 _ r i (outside ("vsin_1",1024) (by decide))]
  rw [frameOriginal9 _ 1024 _ r i (outside ("vmul_5",1024) (by decide))]
  rw [frameOriginal8 _ 1024 _ r i (outside ("vcos_1",1024) (by decide))]

#axiomsClean original_trig_frame

def candidateTrigWrites : List (RegionName × Nat) := [(("candidate_vcos":RegionName),1024),(("candidate_vmul_2":RegionName),1024),(("candidate_vto_copy_1":RegionName),1024),(("candidate_vcat_1":RegionName),1024),(("candidate_vsin":RegionName),1024),(("candidate_vmul_3":RegionName),1024),(("candidate_vto_copy_2":RegionName),1024)]

def candidatePrefixWrites : List (RegionName × Nat) :=
  candidateTrigWrites ++ ([(("candidate_vmul_1":RegionName),512),(("candidate_vcat":RegionName),1024)] ++
    frequencyRegions.map (fun p=>(p.candidate,p.cells)))

attribute [local irreducible] runCandidate7 runCandidate8 runCandidate9 runCandidate10 runCandidate11 runCandidate12 runCandidate13 in
theorem candidate_trig_frame (rest : Algebra Word) (s t : State Word)
    (ran : run (model rest) trigCandidateCode s=some t)
    (r : RegionName) (i : Nat) (outside : FrameOutside candidateTrigWrites r i) :
    t.mem r i=s.mem r i := by
  let s7 := runCandidate7 rest 1024 s
  let s8 := runCandidate8 rest 1024 s7.val
  let s9 := runCandidate9 rest 1024 s8.val
  let s10 := runCandidate10 rest 1024 s9.val
  let s11 := runCandidate11 rest 1024 s10.val
  let s12 := runCandidate12 rest 1024 s11.val
  let s13 := runCandidate13 rest 1024 s12.val
  have direct : run (model rest) trigCandidateCode s=some s13.val := by
    simp only [trigCandidateCode,←widthCandidate7_exact,←widthCandidate8_exact,←widthCandidate9_exact,←widthCandidate10_exact,←widthCandidate11_exact,←widthCandidate12_exact,←widthCandidate13_exact,
      List.append_assoc,run_append,s7.property,s8.property,s9.property,s10.property,s11.property,s12.property,s13.property,Option.bind_some]
  have eq : t=s13.val := Option.some.inj (ran.symm.trans direct)
  subst t
  rw [frameCandidate13 _ 1024 _ r i (outside ("candidate_vto_copy_2",1024) (by decide))]
  rw [frameCandidate12 _ 1024 _ r i (outside ("candidate_vmul_3",1024) (by decide))]
  rw [frameCandidate11 _ 1024 _ r i (outside ("candidate_vsin",1024) (by decide))]
  rw [frameCandidate10 _ 1024 _ r i (outside ("candidate_vcat_1",1024) (by decide))]
  rw [frameCandidate9 _ 1024 _ r i (outside ("candidate_vto_copy_1",1024) (by decide))]
  rw [frameCandidate8 _ 1024 _ r i (outside ("candidate_vmul_2",1024) (by decide))]
  rw [frameCandidate7 _ 1024 _ r i (outside ("candidate_vcos",1024) (by decide))]

#axiomsClean candidate_trig_frame

theorem prefix_frames (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word)
    (fit : PrefixBounds b) (results : PrefixExecution rest b s x y) :
    (∀ r i, FrameOutside originalPrefixWrites r i → x.mem r i=s.mem r i) ∧
    (∀ r i, FrameOutside candidatePrefixWrites r i → y.mem r i=s.mem r i) := by
  obtain ⟨a,a',freq⟩ := paired_frequencies rest b s s fit.originalFrequency fit.candidateFrequency
  have src := fit.originalFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  have dst := fit.candidateFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  obtain ⟨p,p',phase⟩ := paired_angles (selected rest) b a a'
    src fit.positions fit.oldProducts dst fit.newProducts
    (fit.oldTrig _ (by decide)) (fit.newTrig _ (by decide)) freq.same
  constructor
  · intro r i outside
    have beginning := freq.originalTrace.concat phase.originalTrace
    have tail : run (model (selected rest)) trigOriginalCode p=some x := by
      have expected : prefixOriginal=(frequencyOriginalCode++originalPhaseCode)++trigOriginalCode := rfl
      have total := results.originalTrace.ran
      rw [expected,run_append,beginning.ran] at total
      exact total
    rw [original_trig_frame (selected rest) _ _ tail r i outside.left]
    have phaseOutside := outside.right.left
    rw [phase.originalFrame r i
      (phaseOutside ("vto_copy_4",128) (by decide))
      (phaseOutside ("vbmm",512) (by decide))
      (phaseOutside ("vcat_2",1024) (by decide))]
    apply freq.originalFrame
    intro k member
    exact outside.right.right (k.original,k.cells) (List.mem_map.mpr ⟨k,member,rfl⟩)
  · intro r i outside
    have beginning := freq.candidateTrace.concat phase.candidateTrace
    have tail : run (model (selected rest)) trigCandidateCode p'=some y := by
      have expected : prefixCandidate=(frequencyCandidateCode++candidatePhaseCode)++trigCandidateCode := rfl
      have total := results.candidateTrace.ran
      rw [expected,run_append,beginning.ran] at total
      exact total
    rw [candidate_trig_frame (selected rest) _ _ tail r i outside.left]
    have phaseOutside := outside.right.left
    rw [phase.candidateFrame r i
      (phaseOutside ("candidate_vmul_1",512) (by decide))
      (phaseOutside ("candidate_vcat",1024) (by decide))]
    apply freq.candidateFrame
    intro k member
    exact outside.right.right (k.candidate,k.cells) (List.mem_map.mpr ⟨k,member,rfl⟩)

#axiomsClean prefix_frames

end
end VeriTile.Triton.FP.MLARotary.Prefix
