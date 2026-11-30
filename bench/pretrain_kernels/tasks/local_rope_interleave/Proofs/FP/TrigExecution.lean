import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage8
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage9
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage10
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage11
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage12
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage13
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.TrigExecution
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair FrameOriginal FrameCandidate)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private structure PhaseStep (rest : Algebra Word) (b : RegionName→Nat)
    (n : Nat) (oldCode newCode : List ComputeStmt) (oldScratch newScratch : RegionName)
    (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b oldCode s x
  candidateTrace : Trace (model rest) b newCode t y
  words : ∀ (p : Fin 128) (h : Fin 64) (high odd : Bool),
    oldPhaseAddr p h high < n → newPhaseAddr p h odd < n →
      x.mem oldScratch (oldPhaseAddr p h high)=y.mem newScratch (newPhaseAddr p h odd)
  originalFrame : ∀ (r : RegionName) (i : Nat), r ≠ oldScratch ∨ n ≤ i → x.mem r i=s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), r ≠ newScratch ∨ n ≤ i → y.mem r i=t.mem r i

structure TrigStep8 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original8.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate7.surfaceBody t y
  words : FlatPhaseAgree "vcos" "candidate_vcos" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vcos" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vcos" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal8 runCandidate7 in
private theorem stepAt8 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vcat_1") (rread : 8192≤b "candidate_vmul_1")
    (lwrite : n≤b "vcos") (rwrite : n≤b "candidate_vcos") (agree : AllProductsAgree s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal8 n).surfaceBody
      (widthCandidate7 n).surfaceBody "vcos" "candidate_vcos" s t x y := by
  let a := Forward.runOriginal8 rest n s
  let z := runCandidate7 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal8 rest n s b lread fit lwrite⟩,
    ⟨z.property,safeCandidate7 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal8 rest n s,frameCandidate7 rest n t⟩
  intro p h high odd lfit rfit
  exact cos_phase_words rest n n s t p h high odd lfit rfit agree

theorem trig_step8 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vcat_1") (rread : 8192≤b "candidate_vmul_1")
    (lwrite : 16384≤b "vcos") (rwrite : 16384≤b "candidate_vcos") (agree : AllProductsAgree s t) :
    ∃ x y, TrigStep8 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt8 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original8.surfaceBody s x := by
    rw [original8_exact,←Forward.widthOriginal8_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate7.surfaceBody t y := by
    rw [←widthCandidate7_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step8

structure TrigStep9 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original9.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate8.surfaceBody t y
  words : FlatPhaseAgree "vmul_3" "candidate_vmul_3" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vmul_3" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmul_3" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal9 Forward.runCandidate8 in
private theorem stepAt9 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vcos") (rread : 16384≤b "candidate_vcos")
    (lwrite : n≤b "vmul_3") (rwrite : n≤b "candidate_vmul_3") (agree : FlatPhaseAgree "vcos" "candidate_vcos" s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal9 n).surfaceBody
      (Forward.widthCandidate8 n).surfaceBody "vmul_3" "candidate_vmul_3" s t x y := by
  let a := Forward.runOriginal9 rest n s
  let z := Forward.runCandidate8 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal9 rest n s b lread fit lwrite⟩,
    ⟨z.property,Forward.safeCandidate8 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal9 rest n s,Forward.frameCandidate8 rest n t⟩
  intro p h high odd lfit rfit
  exact trigCosScale_words rest n n s t p h high odd lfit rfit agree

theorem trig_step9 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vcos") (rread : 16384≤b "candidate_vcos")
    (lwrite : 16384≤b "vmul_3") (rwrite : 16384≤b "candidate_vmul_3") (agree : FlatPhaseAgree "vcos" "candidate_vcos" s t) :
    ∃ x y, TrigStep9 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt9 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original9.surfaceBody s x := by
    rw [original9_exact,←Forward.widthOriginal9_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate8.surfaceBody t y := by
    rw [candidate8_exact,←Forward.widthCandidate8_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step9

structure TrigStep10 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original10.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate9.surfaceBody t y
  words : FlatPhaseAgree "vsin" "candidate_vsin" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vsin" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vsin" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal10 runCandidate9 in
private theorem stepAt10 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vcat_1") (rread : 8192≤b "candidate_vmul_1")
    (lwrite : n≤b "vsin") (rwrite : n≤b "candidate_vsin") (agree : AllProductsAgree s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal10 n).surfaceBody
      (widthCandidate9 n).surfaceBody "vsin" "candidate_vsin" s t x y := by
  let a := Forward.runOriginal10 rest n s
  let z := runCandidate9 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal10 rest n s b lread fit lwrite⟩,
    ⟨z.property,safeCandidate9 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal10 rest n s,frameCandidate9 rest n t⟩
  intro p h high odd lfit rfit
  exact trigSin_words rest n n s t p h high odd lfit rfit agree

theorem trig_step10 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vcat_1") (rread : 8192≤b "candidate_vmul_1")
    (lwrite : 16384≤b "vsin") (rwrite : 16384≤b "candidate_vsin") (agree : AllProductsAgree s t) :
    ∃ x y, TrigStep10 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt10 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original10.surfaceBody s x := by
    rw [original10_exact,←Forward.widthOriginal10_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate9.surfaceBody t y := by
    rw [←widthCandidate9_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step10

structure TrigStep11 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original11.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate10.surfaceBody t y
  words : FlatPhaseAgree "vmul_4" "candidate_vmul_4" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vmul_4" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmul_4" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal11 Forward.runCandidate10 in
private theorem stepAt11 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vsin") (rread : 16384≤b "candidate_vsin")
    (lwrite : n≤b "vmul_4") (rwrite : n≤b "candidate_vmul_4") (agree : FlatPhaseAgree "vsin" "candidate_vsin" s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal11 n).surfaceBody
      (Forward.widthCandidate10 n).surfaceBody "vmul_4" "candidate_vmul_4" s t x y := by
  let a := Forward.runOriginal11 rest n s
  let z := Forward.runCandidate10 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal11 rest n s b lread fit lwrite⟩,
    ⟨z.property,Forward.safeCandidate10 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal11 rest n s,Forward.frameCandidate10 rest n t⟩
  intro p h high odd lfit rfit
  exact trigSinScale_words rest n n s t p h high odd lfit rfit agree

theorem trig_step11 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vsin") (rread : 16384≤b "candidate_vsin")
    (lwrite : 16384≤b "vmul_4") (rwrite : 16384≤b "candidate_vmul_4") (agree : FlatPhaseAgree "vsin" "candidate_vsin" s t) :
    ∃ x y, TrigStep11 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt11 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original11.surfaceBody s x := by
    rw [original11_exact,←Forward.widthOriginal11_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate10.surfaceBody t y := by
    rw [candidate10_exact,←Forward.widthCandidate10_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step11

structure TrigStep12 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original12.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate11.surfaceBody t y
  words : FlatPhaseAgree "vto_copy_3" "candidate_vto_copy_2" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vto_copy_3" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vto_copy_2" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal12 Forward.runCandidate11 in
private theorem stepAt12 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vmul_3") (rread : 16384≤b "candidate_vmul_3")
    (lwrite : n≤b "vto_copy_3") (rwrite : n≤b "candidate_vto_copy_2") (agree : FlatPhaseAgree "vmul_3" "candidate_vmul_3" s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal12 n).surfaceBody
      (Forward.widthCandidate11 n).surfaceBody "vto_copy_3" "candidate_vto_copy_2" s t x y := by
  let a := Forward.runOriginal12 rest n s
  let z := Forward.runCandidate11 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal12 rest n s b lread fit lwrite⟩,
    ⟨z.property,Forward.safeCandidate11 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal12 rest n s,Forward.frameCandidate11 rest n t⟩
  intro p h high odd lfit rfit
  exact trigCosCast_words rest n n s t p h high odd lfit rfit agree

theorem trig_step12 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vmul_3") (rread : 16384≤b "candidate_vmul_3")
    (lwrite : 16384≤b "vto_copy_3") (rwrite : 16384≤b "candidate_vto_copy_2") (agree : FlatPhaseAgree "vmul_3" "candidate_vmul_3" s t) :
    ∃ x y, TrigStep12 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt12 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original12.surfaceBody s x := by
    rw [original12_exact,←Forward.widthOriginal12_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate11.surfaceBody t y := by
    rw [candidate11_exact,←Forward.widthCandidate11_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step12

structure TrigStep13 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b original13.surfaceBody s x
  candidateTrace : Trace (model rest) b candidate12.surfaceBody t y
  words : FlatPhaseAgree "vto_copy_4" "candidate_vto_copy_3" x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vto_copy_4" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vto_copy_3" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] Forward.runOriginal13 Forward.runCandidate12 in
private theorem stepAt13 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (n : Nat) (fit : n≤16384) (lread : 16384≤b "vmul_4") (rread : 16384≤b "candidate_vmul_4")
    (lwrite : n≤b "vto_copy_4") (rwrite : n≤b "candidate_vto_copy_3") (agree : FlatPhaseAgree "vmul_4" "candidate_vmul_4" s t) :
    ∃ x y, PhaseStep rest b n (Forward.widthOriginal13 n).surfaceBody
      (Forward.widthCandidate12 n).surfaceBody "vto_copy_4" "candidate_vto_copy_3" s t x y := by
  let a := Forward.runOriginal13 rest n s
  let z := Forward.runCandidate12 rest n t
  refine ⟨a.val,z.val,⟨a.property,Forward.safeOriginal13 rest n s b lread fit lwrite⟩,
    ⟨z.property,Forward.safeCandidate12 rest n t b rread fit rwrite⟩,?_,
    Forward.frameOriginal13 rest n s,Forward.frameCandidate12 rest n t⟩
  intro p h high odd lfit rfit
  exact trigSinCast_words rest n n s t p h high odd lfit rfit agree

theorem trig_step13 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (lread : 16384≤b "vmul_4") (rread : 16384≤b "candidate_vmul_4")
    (lwrite : 16384≤b "vto_copy_4") (rwrite : 16384≤b "candidate_vto_copy_3") (agree : FlatPhaseAgree "vmul_4" "candidate_vmul_4" s t) :
    ∃ x y, TrigStep13 rest b s t x y := by
  obtain ⟨x,y,proof⟩ := stepAt13 rest b s t 16384 (Nat.le_refl _) lread rread lwrite rwrite agree
  have oldTrace : Trace (model rest) b original13.surfaceBody s x := by
    rw [original13_exact,←Forward.widthOriginal13_exact]
    exact proof.originalTrace
  have newTrace : Trace (model rest) b candidate12.surfaceBody t y := by
    rw [candidate12_exact,←Forward.widthCandidate12_exact]
    exact proof.candidateTrace
  exact ⟨x,y,oldTrace,newTrace,
    fun p h high odd => proof.words p h high odd (oldPhase_bound p h high) (newPhase_bound p h odd),
    proof.originalFrame,proof.candidateFrame⟩

#axiomsClean trig_step13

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


structure TrigExecution (rest : Algebra Word) (b : RegionName → Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b trigOriginalCode s x
  candidateTrace : Trace (model rest) b trigCandidateCode t y
  cos : FlatPhaseAgree "vto_copy_3" "candidate_vto_copy_2" x y
  sin : FlatPhaseAgree "vto_copy_4" "candidate_vto_copy_3" x y
  originalFrame : FrameOriginal Forward.trigRegions s x
  candidateFrame : FrameCandidate Forward.trigRegions t y

theorem execute_trig (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (lphase : 16384≤b "vcat_1") (rphase : 8192≤b "candidate_vmul_1")
    (capOriginal : ∀ p ∈ Forward.trigRegions, 16384≤b p.original)
    (capCandidate : ∀ p ∈ Forward.trigRegions, 16384≤b p.candidate)
    (agree : AllProductsAgree s t) :
    ∃ x y, TrigExecution rest b s t x y := by
  obtain ⟨s8,t8,step8⟩ := trig_step8 rest b s t lphase rphase
    (capOriginal ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions])) agree
  obtain ⟨s9,t9,step9⟩ := trig_step9 rest b s8 t8
    (capOriginal ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions]))
    (capOriginal ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions])) step8.words
  have carry10 : AllProductsAgree s9 t9 := by
    intro p h high
    rw [step9.originalFrame "vcat_1" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step8.originalFrame "vcat_1" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step9.candidateFrame "candidate_vmul_1" (p.val*64+h.val) (Or.inl (by decide)),
      step8.candidateFrame "candidate_vmul_1" (p.val*64+h.val) (Or.inl (by decide))]
    exact agree p h high
  obtain ⟨s10,t10,step10⟩ := trig_step10 rest b s9 t9 lphase rphase
    (capOriginal ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions])) carry10
  obtain ⟨s11,t11,step11⟩ := trig_step11 rest b s10 t10
    (capOriginal ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions]))
    (capOriginal ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions])) step10.words
  have carry12 : FlatPhaseAgree "vmul_3" "candidate_vmul_3" s11 t11 := by
    intro p h high odd
    rw [step11.originalFrame "vmul_3" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step10.originalFrame "vmul_3" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step11.candidateFrame "candidate_vmul_3" (newPhaseAddr p h odd) (Or.inl (by decide)),
      step10.candidateFrame "candidate_vmul_3" (newPhaseAddr p h odd) (Or.inl (by decide))]
    exact step9.words p h high odd
  obtain ⟨s12,t12,step12⟩ := trig_step12 rest b s11 t11
    (capOriginal ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions]))
    (capOriginal ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [Forward.trigRegions])) carry12
  have carry13 : FlatPhaseAgree "vmul_4" "candidate_vmul_4" s12 t12 := by
    intro p h high odd
    rw [step12.originalFrame "vmul_4" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step12.candidateFrame "candidate_vmul_4" (newPhaseAddr p h odd) (Or.inl (by decide))]
    exact step11.words p h high odd
  obtain ⟨s13,t13,step13⟩ := trig_step13 rest b s12 t12
    (capOriginal ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions]))
    (capOriginal ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [Forward.trigRegions]))
    (capCandidate ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [Forward.trigRegions])) carry13
  refine ⟨s13,t13,?_,?_,?_,step13.words,?_,?_⟩
  · exact step8.originalTrace.concat (step9.originalTrace.concat (step10.originalTrace.concat (step11.originalTrace.concat (step12.originalTrace.concat (step13.originalTrace)))))
  · exact step8.candidateTrace.concat (step9.candidateTrace.concat (step10.candidateTrace.concat (step11.candidateTrace.concat (step12.candidateTrace.concat (step13.candidateTrace)))))
  · intro p h high odd
    rw [step13.originalFrame "vto_copy_3" (oldPhaseAddr p h high) (Or.inl (by decide)),
      step13.candidateFrame "candidate_vto_copy_2" (newPhaseAddr p h odd) (Or.inl (by decide))]
    exact step12.words p h high odd
  · intro r j outside
    rw [step13.originalFrame r j (outside ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [Forward.trigRegions])),
      step12.originalFrame r j (outside ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [Forward.trigRegions])),
      step11.originalFrame r j (outside ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions])),
      step10.originalFrame r j (outside ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions])),
      step9.originalFrame r j (outside ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions])),
      step8.originalFrame r j (outside ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions]))]
  · intro r j outside
    rw [step13.candidateFrame r j (outside ⟨"vto_copy_4","candidate_vto_copy_3",16384⟩ (by simp [Forward.trigRegions])),
      step12.candidateFrame r j (outside ⟨"vto_copy_3","candidate_vto_copy_2",16384⟩ (by simp [Forward.trigRegions])),
      step11.candidateFrame r j (outside ⟨"vmul_4","candidate_vmul_4",16384⟩ (by simp [Forward.trigRegions])),
      step10.candidateFrame r j (outside ⟨"vsin","candidate_vsin",16384⟩ (by simp [Forward.trigRegions])),
      step9.candidateFrame r j (outside ⟨"vmul_3","candidate_vmul_3",16384⟩ (by simp [Forward.trigRegions])),
      step8.candidateFrame r j (outside ⟨"vcos","candidate_vcos",16384⟩ (by simp [Forward.trigRegions]))]

#axiomsClean execute_trig
end
end VeriTile.Triton.FP.RopeLayout.Interleave
