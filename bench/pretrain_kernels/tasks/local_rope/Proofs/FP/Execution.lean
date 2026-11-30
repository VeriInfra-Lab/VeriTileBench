import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.FrequencyExecution
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.TrigExecution
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.TailExecution
namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000

/-- The full declared input, output, and scratch capacities, in interface order. -/
def needs : TailNeeds := [
  (("input0" : RegionName),524288),
  (("out" : RegionName),524288),
  (("vto_copy" : RegionName),64),
  (("vdiv" : RegionName),64),
  (("vpow_1" : RegionName),64),
  (("vreciprocal" : RegionName),64),
  (("vmul" : RegionName),64),
  (("vto_copy_2" : RegionName),128),
  (("vbmm" : RegionName),8192),
  (("vcat_1" : RegionName),16384),
  (("vcos" : RegionName),16384),
  (("vmul_3" : RegionName),16384),
  (("vsin" : RegionName),16384),
  (("vmul_4" : RegionName),16384),
  (("vto_copy_3" : RegionName),16384),
  (("vto_copy_4" : RegionName),16384),
  (("vmul_5" : RegionName),524288),
  (("vneg" : RegionName),262144),
  (("vcat_2" : RegionName),524288),
  (("vmul_6" : RegionName),524288),
  (("vadd" : RegionName),524288),
  (("candidate_vto_copy" : RegionName),64),
  (("candidate_vdiv" : RegionName),64),
  (("candidate_vpow_1" : RegionName),64),
  (("candidate_vreciprocal" : RegionName),64),
  (("candidate_vmul" : RegionName),64),
  (("candidate_vmul_1" : RegionName),8192),
  (("candidate_vcat" : RegionName),16384),
  (("candidate_vcos" : RegionName),16384),
  (("candidate_vmul_3" : RegionName),16384),
  (("candidate_vsin" : RegionName),16384),
  (("candidate_vmul_4" : RegionName),16384),
  (("candidate_vto_copy_2" : RegionName),16384),
  (("candidate_vto_copy_3" : RegionName),16384),
  (("candidate_vmul_5" : RegionName),524288),
  (("candidate_vneg" : RegionName),262144),
  (("candidate_vcat_1" : RegionName),524288),
  (("candidate_vmul_6" : RegionName),524288),
  (("candidate_vadd" : RegionName),524288),
  (("candidate_vcat_2" : RegionName),524288)]

def originalWrites : TailNeeds := [
  (("vto_copy" : RegionName),64),
  (("vdiv" : RegionName),64),
  (("vpow_1" : RegionName),64),
  (("vreciprocal" : RegionName),64),
  (("vmul" : RegionName),64),
  (("vto_copy_2" : RegionName),128),
  (("vbmm" : RegionName),8192),
  (("vcat_1" : RegionName),16384),
  (("vcos" : RegionName),16384),
  (("vmul_3" : RegionName),16384),
  (("vsin" : RegionName),16384),
  (("vmul_4" : RegionName),16384),
  (("vto_copy_3" : RegionName),16384),
  (("vto_copy_4" : RegionName),16384),
  (("vmul_5" : RegionName),524288),
  (("vneg" : RegionName),262144),
  (("vcat_2" : RegionName),524288),
  (("vmul_6" : RegionName),524288),
  (("vadd" : RegionName),524288),
  (("out" : RegionName),524288)]

def candidateWrites : TailNeeds := [
  (("candidate_vto_copy" : RegionName),64),
  (("candidate_vdiv" : RegionName),64),
  (("candidate_vpow_1" : RegionName),64),
  (("candidate_vreciprocal" : RegionName),64),
  (("candidate_vmul" : RegionName),64),
  (("candidate_vmul_1" : RegionName),8192),
  (("candidate_vcat" : RegionName),16384),
  (("candidate_vcos" : RegionName),16384),
  (("candidate_vmul_3" : RegionName),16384),
  (("candidate_vsin" : RegionName),16384),
  (("candidate_vmul_4" : RegionName),16384),
  (("candidate_vto_copy_2" : RegionName),16384),
  (("candidate_vto_copy_3" : RegionName),16384),
  (("candidate_vmul_5" : RegionName),524288),
  (("candidate_vneg" : RegionName),262144),
  (("candidate_vcat_1" : RegionName),524288),
  (("candidate_vmul_6" : RegionName),524288),
  (("candidate_vadd" : RegionName),524288),
  (("candidate_vcat_2" : RegionName),524288),
  (("out" : RegionName),524288)]

def Exterior (regions : TailNeeds) (r : RegionName) (j : Nat) : Prop :=
  ∀ p ∈ regions, r ≠ p.1 ∨ p.2 ≤ j

def rotatedOriginalCode :=
  original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++
  original17.surfaceBody ++ original18.surfaceBody ++ original19.surfaceBody

def rotatedCandidateCode :=
  candidate13.surfaceBody ++ candidate14.surfaceBody ++ candidate15.surfaceBody ++
  candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody

structure RotationExecution (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b rotatedOriginalCode s x
  candidateTrace : Trace (model rest) b rotatedCandidateCode t y
  same : ∀ i : Coordinate, x.mem "out" (inputLayout i)=y.mem "out" (inputLayout i)
  originalFrame : ∀ r j, Exterior originalWrites r j → x.mem r j=s.mem r j
  candidateFrame : ∀ r j, Exterior candidateWrites r j → y.mem r j=t.mem r j

theorem paired_rotation (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (bounded : needs.Fits b)
    (inputs : ∀ i, i<524288 → s.mem "input0" i=t.mem "input0" i)
    (cos : (⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ : RegionPair).ReadsAgree s t)
    (sin : (⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ : RegionPair).ReadsAgree s t) :
    ∃ x y, RotationExecution rest b s t x y := by
  have caps14 : tailNeeds14.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds14,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h <;> rw [h] <;> simp [needs]
  have caps15 : tailNeeds15.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds15,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h <;> rw [h] <;> simp [needs]
  have caps16 : tailNeeds16.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds16,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h <;> rw [h] <;> simp [needs]
  have caps17 : tailNeeds17.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds17,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> simp [needs]
  have caps18 : tailNeeds18.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds18,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> simp [needs]
  have capsCopy : tailCopyNeeds.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailCopyNeeds,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h <;> rw [h] <;> simp [needs]
  have caps19 : tailNeeds19.Fits b := by
    intro x hx
    apply bounded x
    simp only [tailNeeds19,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h <;> rw [h] <;> simp [needs]

  obtain ⟨s14,t14,tr14,product1⟩ := tail_step14 rest b s t caps14 inputs cos
  have input14 : ∀ j, j<524288 → s14.mem "input0" j=t14.mem "input0" j := by
    intro j hj
    rw [tr14.originalFrame "input0" j (Or.inl (by decide)),tr14.candidateFrame "input0" j (Or.inl (by decide))]
    exact inputs j hj
  obtain ⟨s15,t15,tr15,negative⟩ := tail_step15 rest b s14 t14 caps15 input14
  have input15 : ∀ j, j<524288 → s15.mem "input0" j=t15.mem "input0" j := by
    intro j hj
    rw [tr15.originalFrame "input0" j (Or.inl (by decide)),tr15.candidateFrame "input0" j (Or.inl (by decide))]
    exact input14 j hj
  obtain ⟨s16,t16,tr16,rotation⟩ := tail_step16 rest b s15 t15 caps16 input15 negative
  have sin16 : (⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ : RegionPair).ReadsAgree s16 t16 := by
    intro j hj
    rw [tr16.originalFrame "vto_copy_4" j (Or.inl (by decide)),
      tr15.originalFrame "vto_copy_4" j (Or.inl (by decide)),
      tr14.originalFrame "vto_copy_4" j (Or.inl (by decide)),
      tr16.candidateFrame "candidate_vto_copy_3" j (Or.inl (by decide)),
      tr15.candidateFrame "candidate_vto_copy_3" j (Or.inl (by decide)),
      tr14.candidateFrame "candidate_vto_copy_3" j (Or.inl (by decide))]
    exact sin j hj
  obtain ⟨s17,t17,tr17,product2⟩ := tail_step17 rest b s16 t16 caps17 rotation sin16
  have product17 (i : Coordinate) :
      s17.mem "vmul_5" (inputLayout i)=t17.mem "candidate_vmul_5" (positionLayout i) := by
    rw [tr17.originalFrame "vmul_5" _ (Or.inl (by decide)),
      tr16.originalFrame "vmul_5" _ (Or.inl (by decide)),
      tr15.originalFrame "vmul_5" _ (Or.inl (by decide)),
      tr17.candidateFrame "candidate_vmul_5" _ (Or.inl (by decide)),
      tr16.candidateFrame "candidate_vmul_5" _ (Or.inl (by decide)),
      tr15.candidateFrame "candidate_vmul_5" _ (Or.inl (by decide))]
    exact product1 i
  obtain ⟨s18,t17',tr18,sum⟩ := tail_step18 rest b s17 t17 caps18 product17 product2
  obtain ⟨t18,copyT,copyWords,copyFrame⟩ := tail_copy rest b t17' capsCopy
  have same18 (i : Coordinate) : (s18.mem "vadd" (inputLayout i)).read .bf16 =
      (t18.mem "candidate_vcat_2" (positionLayout i)).read .bf16 := by
    rw [copyWords i,sum i]
  obtain ⟨x,y,tr19,observed⟩ := tail_step19 rest b s18 t18 caps19 same18
  refine ⟨x,y,?_,?_,observed,?_,?_⟩
  · exact tr14.originalTrace.concat (tr15.originalTrace.concat (tr16.originalTrace.concat
      (tr17.originalTrace.concat (tr18.originalTrace.concat tr19.originalTrace))))
  · exact tr14.candidateTrace.concat (tr15.candidateTrace.concat (tr16.candidateTrace.concat
      (tr17.candidateTrace.concat (tr18.candidateTrace.concat (copyT.concat tr19.candidateTrace)))))
  · intro r j exterior
    rw [tr19.originalFrame r j (exterior ("out",524288) (by simp [originalWrites])),
      tr18.originalFrame r j (exterior ("vadd",524288) (by simp [originalWrites])),
      tr17.originalFrame r j (exterior ("vmul_6",524288) (by simp [originalWrites])),
      tr16.originalFrame r j (exterior ("vcat_2",524288) (by simp [originalWrites])),
      tr15.originalFrame r j (exterior ("vneg",262144) (by simp [originalWrites])),
      tr14.originalFrame r j (exterior ("vmul_5",524288) (by simp [originalWrites]))]
  · intro r j exterior
    rw [tr19.candidateFrame r j (exterior ("out",524288) (by simp [candidateWrites])),
      copyFrame r j (exterior ("candidate_vcat_2",524288) (by simp [candidateWrites])),
      tr18.candidateFrame r j (exterior ("candidate_vadd",524288) (by simp [candidateWrites])),
      tr17.candidateFrame r j (exterior ("candidate_vmul_6",524288) (by simp [candidateWrites])),
      tr16.candidateFrame r j (exterior ("candidate_vcat_1",524288) (by simp [candidateWrites])),
      tr15.candidateFrame r j (exterior ("candidate_vneg",262144) (by simp [candidateWrites])),
      tr14.candidateFrame r j (exterior ("candidate_vmul_5",524288) (by simp [candidateWrites]))]


#axiomsClean paired_rotation
end
end VeriTile.Triton.FP.RopeLayout.Forward
