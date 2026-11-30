import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig8
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig9
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig10
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig11
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig12
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.Trig13
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.AngleCopy
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 11000000

def trigOriginalCode :=
  original8.surfaceBody ++ original9.surfaceBody ++ original10.surfaceBody ++
  original11.surfaceBody ++ original12.surfaceBody ++ original13.surfaceBody

def trigCandidateCode :=
  candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++
  candidate10.surfaceBody ++ candidate11.surfaceBody ++ candidate12.surfaceBody ++ candidate13.surfaceBody

def sourceAngles : RegionPair := ⟨"vcat_2","candidate_vcat",1024⟩
def cosineWords : RegionPair := ⟨"vto_copy_5","candidate_vto_copy_1",1024⟩
def sineWords : RegionPair := ⟨"vto_copy_6","candidate_vto_copy_2",1024⟩

def angleOffset (j : Nat) := (j/8%128)*4+j%4

def sourceProducts (s : State Word) : Prop := ∀ (j : Fin 1024),
  s.mem "candidate_vcat" j.val=Cell.mk .real ((s.mem "candidate_vmul_1" (angleOffset j.val)).read .real)

def originalTrigRegions : List RegionName :=
  ["vcos_1","vmul_5","vsin_1","vmul_6","vto_copy_5","vto_copy_6"]

def candidateTrigRegions : List RegionName :=
  ["candidate_vcos","candidate_vmul_2","candidate_vto_copy_1","candidate_vcat_1",
   "candidate_vsin","candidate_vmul_3","candidate_vto_copy_2"]

structure TrigExecution (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b trigOriginalCode s x
  candidateTrace : Trace (model rest) b trigCandidateCode t y
  cos : cosineWords.ReadsAgree x y
  sin : sineWords.ReadsAgree x y
  originalFrame : ∀ r j, r∉originalTrigRegions → x.mem r j=s.mem r j
  candidateFrame : ∀ r j, r∉candidateTrigRegions → y.mem r j=t.mem r j

attribute [local irreducible] runCandidate9 runCandidate10 runOriginal12 in
theorem paired_trig (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (oldCap : ∀ (r : RegionName), r∈("vcat_2":RegionName)::originalTrigRegions → 1024≤b r)
    (newCap : ∀ (r : RegionName), r∈("candidate_vcat":RegionName)::candidateTrigRegions → 1024≤b r)
    (productCap : 512≤b "candidate_vmul_1")
    (phase : sourceAngles.ReadsAgree s t) (products : sourceProducts t) :
    ∃ x y, TrigExecution rest b s t x y := by
  obtain ⟨s8,t7,tr8⟩ := paired8 rest b s t (oldCap _ (by decide)) (newCap _ (by decide))
    (oldCap _ (by decide)) (newCap _ (by decide)) phase
  obtain ⟨s9,t8,tr9⟩ := paired9 rest b s8 t7 (oldCap _ (by decide)) (newCap _ (by decide))
    (oldCap _ (by decide)) (newCap _ (by decide)) tr8.sameResult
  let t9 := runCandidate9 rest 1024 t8
  have c9 : Trace (model rest) b candidate9.surfaceBody t8 t9.val := by
    rw [←widthCandidate9_exact]
    exact ⟨t9.property,safeCandidate9 rest _ t8 b (newCap _ (by decide)) (by decide) (newCap _ (by decide))⟩
  let t10 := runCandidate10 rest 1024 t9.val
  have c10 : Trace (model rest) b candidate10.surfaceBody t9.val t10.val := by
    rw [←widthCandidate10_exact]
    exact ⟨t10.property,safeCandidate10 rest _ t9.val b productCap (by decide) (newCap _ (by decide))⟩
  have samePhase : ∀ j, j<1024 → s9.mem "vcat_2" j=t10.val.mem "candidate_vcat_1" j := by
    intro j within
    rw [tr9.originalFrame _ _ (Or.inl (by decide)),tr8.originalFrame _ _ (Or.inl (by decide))]
    have original := phase j within
    change s.mem "vcat_2" j=t.mem "candidate_vcat" j at original
    rw [original,products ⟨j,within⟩,repeated_angle_at rest _ t9.val ⟨j,within⟩]
    unfold angleOffset
    rw [frameCandidate9 _ _ _ _ _ (Or.inl (by decide)),tr9.candidateFrame _ _ (Or.inl (by decide)),
      tr8.candidateFrame _ _ (Or.inl (by decide))]
  obtain ⟨s10,t11,tr10⟩ := paired10 rest b s9 t10.val (oldCap _ (by decide)) (newCap _ (by decide))
    (oldCap _ (by decide)) (newCap _ (by decide)) samePhase
  obtain ⟨s11,t12,tr11⟩ := paired11 rest b s10 t11 (oldCap _ (by decide)) (newCap _ (by decide))
    (oldCap _ (by decide)) (newCap _ (by decide)) tr10.sameResult
  let s12 := runOriginal12 rest 1024 s11
  have o12 : Trace (model rest) b original12.surfaceBody s11 s12.val := by
    rw [←widthOriginal12_exact]
    exact ⟨s12.property,safeOriginal12 rest _ s11 b (oldCap _ (by decide)) (by decide) (oldCap _ (by decide))⟩
  have sameCosMass : ∀ i, i<1024 → s11.mem "vmul_5" i=t8.mem "candidate_vmul_2" i := by
    intro i within
    rw [tr11.originalFrame _ _ (Or.inl (by decide)),tr10.originalFrame _ _ (Or.inl (by decide))]
    exact tr9.sameResult i within
  have sinMass : ∀ i, i<1024 → s12.val.mem "vmul_6" i=t12.mem "candidate_vmul_3" i := by
    intro i within
    rw [frameOriginal12 _ _ _ _ _ (Or.inl (by decide))]
    exact tr11.sameResult i within
  obtain ⟨s13,t13,tr13⟩ := paired13 rest b s12.val t12 (oldCap _ (by decide)) (newCap _ (by decide))
    (oldCap _ (by decide)) (newCap _ (by decide)) sinMass
  refine ⟨s13,t13,?_,?_,?_,tr13.sameResult,?_,?_⟩
  · exact tr8.originalTrace.concat (tr9.originalTrace.concat (tr10.originalTrace.concat
      (tr11.originalTrace.concat (o12.concat tr13.originalTrace))))
  · exact tr8.candidateTrace.concat (tr9.candidateTrace.concat (c9.concat (c10.concat
      (tr10.candidateTrace.concat (tr11.candidateTrace.concat tr13.candidateTrace)))))
  · intro i within
    change s13.mem "vto_copy_5" i=t13.mem "candidate_vto_copy_1" i
    rw [tr13.originalFrame _ _ (Or.inl (by decide)),tr13.candidateFrame _ _ (Or.inl (by decide)),
      tr11.candidateFrame _ _ (Or.inl (by decide)),tr10.candidateFrame _ _ (Or.inl (by decide)),
      frameCandidate10 _ _ _ _ _ (Or.inl (by decide))]
    exact balanced12 rest _ s11 t8 (by decide) sameCosMass ⟨i,within⟩
  · intro r i outside
    have keep (region : RegionName) (inList : region∈originalTrigRegions) : r≠region := by
      rintro rfl
      exact outside inList
    rw [tr13.originalFrame _ _ (Or.inl (keep _ (by decide))),
      frameOriginal12 _ _ _ _ _ (Or.inl (keep _ (by decide))),
      tr11.originalFrame _ _ (Or.inl (keep _ (by decide))),tr10.originalFrame _ _ (Or.inl (keep _ (by decide))),
      tr9.originalFrame _ _ (Or.inl (keep _ (by decide))),tr8.originalFrame _ _ (Or.inl (keep _ (by decide)))]
  · intro r i outside
    have keep (region : RegionName) (inList : region∈candidateTrigRegions) : r≠region := by
      rintro rfl
      exact outside inList
    rw [tr13.candidateFrame _ _ (Or.inl (keep _ (by decide))),
      tr11.candidateFrame _ _ (Or.inl (keep _ (by decide))),tr10.candidateFrame _ _ (Or.inl (keep _ (by decide))),
      frameCandidate10 _ _ _ _ _ (Or.inl (keep _ (by decide))),
      frameCandidate9 _ _ _ _ _ (Or.inl (keep _ (by decide))),
      tr9.candidateFrame _ _ (Or.inl (keep _ (by decide))),tr8.candidateFrame _ _ (Or.inl (keep _ (by decide)))]

#axiomsClean paired_trig
end
end VeriTile.Triton.FP.MLARotary.Prefix
