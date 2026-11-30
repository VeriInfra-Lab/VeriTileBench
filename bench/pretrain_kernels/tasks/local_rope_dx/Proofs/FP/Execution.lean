import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Merge
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Output
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Execution
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds Exterior)
noncomputable section
set_option maxHeartbeats 17000000
set_option maxRecDepth 18000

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
  (("vmul_9" : RegionName),524288),
  (("vneg_2" : RegionName),262144),
  (("vslice_backward" : RegionName),524288),
  (("vslice_backward_1" : RegionName),524288),
  (("vadd_2" : RegionName),524288),
  (("vmul_10" : RegionName),524288),
  (("vadd_3" : RegionName),524288),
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
  (("candidate_vmul_7" : RegionName),524288),
  (("candidate_vneg_1" : RegionName),262144),
  (("candidate_vcat_3" : RegionName),524288),
  (("candidate_vmul_8" : RegionName),524288),
  (("candidate_vadd_1" : RegionName),524288),
  (("candidate_vslice_backward" : RegionName),524288),
  (("candidate_vadd_2" : RegionName),524288)]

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
  (("vmul_9" : RegionName),524288),
  (("vneg_2" : RegionName),262144),
  (("vslice_backward" : RegionName),524288),
  (("vslice_backward_1" : RegionName),524288),
  (("vadd_2" : RegionName),524288),
  (("vmul_10" : RegionName),524288),
  (("vadd_3" : RegionName),524288),
  (("out" : RegionName),524288)]

def tailOriginalCode :=
  original14.surfaceBody ++
  original15.surfaceBody ++
  original16.surfaceBody ++
  original17.surfaceBody ++
  original18.surfaceBody ++
  original19.surfaceBody ++
  original20.surfaceBody ++
  original21.surfaceBody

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
  (("candidate_vmul_7" : RegionName),524288),
  (("candidate_vneg_1" : RegionName),262144),
  (("candidate_vcat_3" : RegionName),524288),
  (("candidate_vmul_8" : RegionName),524288),
  (("candidate_vadd_1" : RegionName),524288),
  (("candidate_vslice_backward" : RegionName),524288),
  (("candidate_vadd_2" : RegionName),524288),
  (("out" : RegionName),524288)]

def tailCandidateCode :=
  candidate13.surfaceBody ++
  candidate14.surfaceBody ++
  candidate15.surfaceBody ++
  candidate16.surfaceBody ++
  candidate17.surfaceBody ++
  candidate18.surfaceBody ++
  candidate19.surfaceBody ++
  candidate20.surfaceBody


structure TailExecution (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b tailOriginalCode s x
  candidateTrace : Trace (model rest) b tailCandidateCode t y
  same : ∀ a : Coordinate, x.mem "out" (inputLayout a)=y.mem "out" (inputLayout a)
  originalFrame : ∀ r i, Exterior originalWrites r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, Exterior candidateWrites r i → y.mem r i=t.mem r i

theorem tail (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (bounded : needs.Fits b) (input : ∀ i, i<524288 → s.mem "input0" i=t.mem "input0" i)
    (cos : (⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ : RegionPair).ReadsAgree s t)
    (sin : (⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ : RegionPair).ReadsAgree s t) :
    ∃ x y, TailExecution rest b s t x y := by
  have bgradNeeds14 : gradNeeds14.Fits b := by
    intro p inside
    apply bounded p
    simp only [gradNeeds14,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h | h <;> subst p <;> simp [needs]
  have bgradNeeds15 : gradNeeds15.Fits b := by
    intro p inside
    apply bounded p
    simp only [gradNeeds15,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h <;> subst p <;> simp [needs]
  have bgradNeeds19 : gradNeeds19.Fits b := by
    intro p inside
    apply bounded p
    simp only [gradNeeds19,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h | h <;> subst p <;> simp [needs]
  have brotateNeeds : rotateNeeds.Fits b := by
    intro p inside
    apply bounded p
    simp only [rotateNeeds,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h | h | h | h | h <;> subst p <;> simp [needs]
  have bmergeNeeds : mergeNeeds.Fits b := by
    intro p inside
    apply bounded p
    simp only [mergeNeeds,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h | h | h | h | h | h <;> subst p <;> simp [needs]
  have boutputNeeds : outputNeeds.Fits b := by
    intro p inside
    apply bounded p
    simp only [outputNeeds,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h <;> subst p <;> simp [needs]

  obtain ⟨s14,t13,prodSin,sines⟩ := grad_step14 rest b s t bgradNeeds14 input sin
  obtain ⟨s15,t14,neg,negative⟩ := grad_step15 rest b s14 t13 bgradNeeds15 sines
  have kept (i : Coordinate) : s15.mem "vmul_9" (inputLayout i)=t14.mem "candidate_vmul_7" (positionLayout i) := by
    rw [neg.originalFrame "vmul_9" _ (Or.inl (by decide)),neg.candidateFrame "candidate_vmul_7" _ (Or.inl (by decide))]
    exact sines i
  obtain ⟨s18,t15,rotated⟩ := rotate rest b s15 t14 brotateNeeds kept negative
  have inputAfter (i : Nat) (hi : i<524288) : s18.mem "input0" i=t15.mem "input0" i := by
    rw [rotated.referenceFrame "input0" i (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      rotated.transformedFrame "input0" i (Or.inl (by decide)),
      neg.originalFrame "input0" i (Or.inl (by decide)),neg.candidateFrame "input0" i (Or.inl (by decide)),
      prodSin.originalFrame "input0" i (Or.inl (by decide)),prodSin.candidateFrame "input0" i (Or.inl (by decide))]
    exact input i hi
  have cosAfter : (⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ : RegionPair).ReadsAgree s18 t15 := by
    intro i hi
    rw [rotated.referenceFrame "vto_copy_3" i (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      rotated.transformedFrame "candidate_vto_copy_2" i (Or.inl (by decide)),
      neg.originalFrame "vto_copy_3" i (Or.inl (by decide)),neg.candidateFrame "candidate_vto_copy_2" i (Or.inl (by decide)),
      prodSin.originalFrame "vto_copy_3" i (Or.inl (by decide)),prodSin.candidateFrame "candidate_vto_copy_2" i (Or.inl (by decide))]
    exact cos i hi
  obtain ⟨s19,t16,prodCos,cosines⟩ := grad_step19 rest b s18 t15 bgradNeeds19 inputAfter cosAfter
  have rotReady (i : Coordinate) : ((s19.mem "vadd_2" (inputLayout i)).read .bf16).bf =
      bfAdd zero ((t16.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf := by
    rw [prodCos.originalFrame "vadd_2" _ (Or.inl (by decide)),
      prodCos.candidateFrame "candidate_vcat_3" _ (Or.inl (by decide))]
    exact rotated.relation i
  obtain ⟨s20,t19,joined⟩ := merge rest b s19 t16 bmergeNeeds rotReady cosines
  obtain ⟨x,y,calculated,words⟩ := grad_output rest b s20 t19 boutputNeeds (fun i =>
    congrArg (Cell.read .bf16) (joined.outputs i))
  refine ⟨x,y,?_,?_,words,?_,?_⟩
  · have trace := prodSin.originalTrace.concat (neg.originalTrace.concat (rotated.referenceTrace.concat
      (prodCos.originalTrace.concat (joined.referenceTrace.concat calculated.originalTrace))))
    simpa only [tailOriginalCode,List.append_assoc] using trace
  · have trace := prodSin.candidateTrace.concat (neg.candidateTrace.concat (rotated.candidateTrace.concat
      (prodCos.candidateTrace.concat (joined.candidateTrace.concat calculated.candidateTrace))))
    simpa only [tailCandidateCode,List.append_assoc] using trace
  · intro r j outer
    rw [calculated.originalFrame r j (outer ("out",524288) (by simp [originalWrites])),
      joined.referenceFrame r j (outer ("vadd_3",524288) (by simp [originalWrites])),
      prodCos.originalFrame r j (outer ("vmul_10",524288) (by simp [originalWrites])),
      rotated.referenceFrame r j (outer ("vslice_backward",524288) (by simp [originalWrites]))
        (outer ("vslice_backward_1",524288) (by simp [originalWrites]))
        (outer ("vadd_2",524288) (by simp [originalWrites])),
      neg.originalFrame r j (outer ("vneg_2",262144) (by simp [originalWrites])),
      prodSin.originalFrame r j (outer ("vmul_9",524288) (by simp [originalWrites]))]
  · intro r j outer
    rw [calculated.candidateFrame r j (outer ("out",524288) (by simp [candidateWrites])),
      joined.transformedFrame r j (outer ("candidate_vadd_1",524288) (by simp [candidateWrites]))
        (outer ("candidate_vslice_backward",524288) (by simp [candidateWrites]))
        (outer ("candidate_vadd_2",524288) (by simp [candidateWrites])),
      prodCos.candidateFrame r j (outer ("candidate_vmul_8",524288) (by simp [candidateWrites])),
      rotated.transformedFrame r j (outer ("candidate_vcat_3",524288) (by simp [candidateWrites])),
      neg.candidateFrame r j (outer ("candidate_vneg_1",262144) (by simp [candidateWrites])),
      prodSin.candidateFrame r j (outer ("candidate_vmul_7",524288) (by simp [candidateWrites]))]

#axiomsClean tail
end
end VeriTile.Triton.FP.RopeLayout.Gradient
