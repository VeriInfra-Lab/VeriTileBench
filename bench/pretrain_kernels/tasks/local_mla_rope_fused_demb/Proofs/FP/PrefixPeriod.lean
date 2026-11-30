import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.TrigPeriod
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 16000000

theorem phase_period (s t : State Word) (paired : sourceAngles.ReadsAgree s t)
    (products : sourceProducts t) : RepeatedHalf s.mem "vcat_2" := by
  intro row lane
  obtain ⟨lo,hi⟩ := halve row lane
  have low := paired _ lo
  have high := paired _ hi
  change s.mem "vcat_2" (row.val*8+lane.val)=t.mem "candidate_vcat" (row.val*8+lane.val) at low
  change s.mem "vcat_2" (row.val*8+lane.val+4)=t.mem "candidate_vcat" (row.val*8+lane.val+4) at high
  rw [low,high,products ⟨_,lo⟩,products ⟨_,hi⟩]
  have same : angleOffset (row.val*8+lane.val)=angleOffset (row.val*8+lane.val+4) := by
    unfold angleOffset
    have hr := row.isLt
    have hl := lane.isLt
    omega
  exact congrArg (fun offset=>Cell.mk .real ((t.mem "candidate_vmul_1" offset).read .real)) same

attribute [local irreducible] runOriginal8 runOriginal9 runOriginal10
  runOriginal11 runOriginal12 runOriginal13 in
theorem original_trig_period (rest : Algebra Word) (s endState : State Word)
    (ran : run (model rest) trigOriginalCode s=some endState)
    (angles : RepeatedHalf s.mem "vcat_2") :
    RepeatedHalf endState.mem "vto_copy_5" ∧ RepeatedHalf endState.mem "vto_copy_6" := by
  let a := runOriginal8 rest 1024 s
  let b := runOriginal9 rest 1024 a.val
  let c := runOriginal10 rest 1024 b.val
  let d := runOriginal11 rest 1024 c.val
  let e := runOriginal12 rest 1024 d.val
  let f := runOriginal13 rest 1024 e.val
  have ranAll : run (model rest) trigOriginalCode s=some f.val := by
    simp only [trigOriginalCode,←widthOriginal8_exact,←widthOriginal9_exact,←widthOriginal10_exact,
      ←widthOriginal11_exact,←widthOriginal12_exact,←widthOriginal13_exact,List.append_assoc,run_append,
      a.property,b.property,c.property,d.property,e.property,f.property,Option.bind_some]
  have done : endState=f.val := Option.some.inj (ran.symm.trans ranAll)
  subst endState
  have cos0 := periodOriginal8 rest s angles
  have cos1 := periodOriginal9 rest a.val cos0
  have angle1 : RepeatedHalf b.val.mem "vcat_2" := by
    intro row lane
    simp only [b,frameOriginal9 _ _ _ ("vcat_2":RegionName) _ (Or.inl (by decide)),a,frameOriginal8 _ _ _ ("vcat_2":RegionName) _ (Or.inl (by decide))]
    exact angles row lane
  have sin0 := periodOriginal10 rest b.val angle1
  have sin1 := periodOriginal11 rest c.val sin0
  have cos2 : RepeatedHalf d.val.mem "vmul_5" := by
    intro row lane
    simp only [d,frameOriginal11 _ _ _ ("vmul_5":RegionName) _ (Or.inl (by decide)),c,frameOriginal10 _ _ _ ("vmul_5":RegionName) _ (Or.inl (by decide))]
    exact cos1 row lane
  have cos3 := periodOriginal12 rest d.val cos2
  have sin2 : RepeatedHalf e.val.mem "vmul_6" := by
    intro row lane
    simp only [e,frameOriginal12 _ _ _ ("vmul_6":RegionName) _ (Or.inl (by decide))]
    exact sin1 row lane
  refine ⟨?_,periodOriginal13 rest e.val sin2⟩
  intro row lane
  simp only [f,frameOriginal13 _ _ _ ("vto_copy_5":RegionName) _ (Or.inl (by decide))]
  exact cos3 row lane

theorem prefix_period (rest : Algebra Word) (b : RegionName→Nat) (s x y : State Word)
    (fit : PrefixBounds b) (results : PrefixExecution rest b s x y) :
    RepeatedHalf x.mem "vto_copy_5" ∧ RepeatedHalf x.mem "vto_copy_6" := by
  obtain ⟨a,a',freq⟩ := paired_frequencies rest b s s fit.originalFrequency fit.candidateFrequency
  have src := fit.originalFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  have dst := fit.candidateFrequency ⟨"vmul","candidate_vmul",4⟩ (by decide)
  obtain ⟨p,p',phase⟩ := paired_angles (selected rest) b a a'
    src fit.positions fit.oldProducts dst fit.newProducts
    (fit.oldTrig _ (by decide)) (fit.newTrig _ (by decide)) freq.same
  have start := freq.originalTrace.concat phase.originalTrace
  have suffix : run (model (selected rest)) trigOriginalCode p=some x := by
    have expected : prefixOriginal=(frequencyOriginalCode++originalPhaseCode)++trigOriginalCode := rfl
    have total := results.originalTrace.ran
    rw [expected,run_append,start.ran] at total
    exact total
  exact original_trig_period (selected rest) p x suffix
    (phase_period p p' (fun i hi=>phase.angle ⟨i,hi⟩) phase.candidateAngle)

theorem coefficient_reads (left right : RegionName) (s t : State Word)
    (agree : (⟨left,right,1024⟩ : RegionPair).ReadsAgree s t)
    (repeatHalf : RepeatedHalf s.mem left) :
    ∀ (row : Fin 128) (lane : Fin 4) (half : Fin 2),
      s.mem left (row.val*8+lane.val)=t.mem right (row.val*8+lane.val+half.val*4) := by
  intro row lane half
  obtain ⟨lo,hi⟩ := halve row lane
  fin_cases half
  · exact agree _ lo
  · exact (repeatHalf row lane).trans (agree _ hi)
#axiomsClean coefficient_reads
#axiomsClean phase_period
#axiomsClean original_trig_period
#axiomsClean prefix_period
end
end VeriTile.Triton.FP.MLARotary.Prefix
