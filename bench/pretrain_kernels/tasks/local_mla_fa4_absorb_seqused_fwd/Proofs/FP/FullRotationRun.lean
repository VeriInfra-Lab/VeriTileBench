import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FullRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullRotationRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricRun (PreservesOtherRegions preserve)
open FiniteAngleCast (FiniteMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000

private abbrev limits := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem preserve_zeros {s t : State Word} {output r : RegionName} {n : Nat}
    (frame : PreservesOtherRegions output s t) (outside : r ≠ output)
    (zeros : ZeroMemory s r n) : ZeroMemory t r n := by
  intro i live
  obtain ⟨sign, word⟩ := zeros i live
  exact ⟨sign, (frame r i outside).trans word⟩

private theorem preserve_finite {s t : State Word} {output r : RegionName} {n : Nat}
    (frame : PreservesOtherRegions output s t) (outside : r ≠ output)
    (finite : FiniteMemory s r n) : FiniteMemory t r n := by
  intro i live
  obtain ⟨v, word, decoded⟩ := finite i live
  exact ⟨v, (frame r i outside).trans word, decoded⟩

#axiomsClean pin
#axiomsClean preserve_zeros
#axiomsClean preserve_finite

namespace Query

open ReferenceQueryRotationCode

private theorem stage (rest : Algebra Word) (which : Stage) (s : State Word) :
    Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body).drop (layout which).offset |>.take 5)
      s (evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  have trace : Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin trace (source which), frame m (layout which).rows which s⟩

private theorem partition :
    ((body).drop 300).take 5 ++ (((body).drop 305).take 5 ++ (((body).drop 310).take 5 ++
      (((body).drop 315).take 5 ++ (((body).drop 320).take 5 ++ (((body).drop 325).take 5 ++ (((body).drop 330).take 5)))))) =
    ((body).drop 300).take 35 := by
  rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (projected : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (cosWords : FiniteMemory s "vto_copy_14" 18432)
    (sinWords : FiniteMemory s "vto_copy_15" 18432) :
    ∃ t, Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body).drop 300 |>.take 35) s t ∧
      ZeroMemory t "vcat_5" 147456 ∧
      (∀ r i, (∀ which : Stage, r ≠ (layout which).output) → t.mem r i = s.mem r i) := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .evenDirect).rows .evenDirect s).val
  let b := (evaluate m (layout .oddCross).rows .oddCross a).val
  let c := (evaluate m (layout .even).rows .even b).val
  let d := (evaluate m (layout .oddDirect).rows .oddDirect c).val
  let e := (evaluate m (layout .evenCross).rows .evenCross d).val
  let f := (evaluate m (layout .odd).rows .odd e).val
  let g := (evaluate m (layout .pack).rows .pack f).val
  obtain ⟨ra, fa⟩ := stage rest .evenDirect s
  obtain ⟨rb, fb⟩ := stage rest .oddCross a
  obtain ⟨rc, fc⟩ := stage rest .even b
  obtain ⟨rd, fd⟩ := stage rest .oddDirect c
  obtain ⟨re, fe⟩ := stage rest .evenCross d
  obtain ⟨rf, ff⟩ := stage rest .odd e
  obtain ⟨rg, fg⟩ := stage rest .pack f
  have projectionA := preserve fa (r := "vmm_1") (by decide) projected
  have projectionB := preserve fb (r := "vmm_1") (by decide) projectionA
  have projectionC := preserve fc (r := "vmm_1") (by decide) projectionB
  have projectionD := preserve fd (r := "vmm_1") (by decide) projectionC
  have cosA := preserve_finite fa (r := "vto_copy_14") (by decide) cosWords
  have cosB := preserve_finite fb (r := "vto_copy_14") (by decide) cosA
  have cosC := preserve_finite fc (r := "vto_copy_14") (by decide) cosB
  have sinA := preserve_finite fa (r := "vto_copy_15") (by decide) sinWords
  have sinB := preserve_finite fb (r := "vto_copy_15") (by decide) sinA
  have sinC := preserve_finite fc (r := "vto_copy_15") (by decide) sinB
  have sinD := preserve_finite fd (r := "vto_copy_15") (by decide) sinC
  have za := FullRotationWords.Query.evenDirect m (layout .evenDirect).rows s (by decide) projected cosWords
  have zb := FullRotationWords.Query.oddCross m (layout .oddCross).rows a (by decide) projectionA sinA
  have zc := FullRotationWords.Query.even m (layout .even).rows b (by decide)
    (preserve_zeros fb (by decide : "vmul_13" ≠ (layout .oddCross).output) za) zb
  have zd := FullRotationWords.Query.oddDirect m (layout .oddDirect).rows c (by decide) projectionC cosC
  have ze := FullRotationWords.Query.evenCross m (layout .evenCross).rows d (by decide) projectionD sinD
  have zf := FullRotationWords.Query.odd m (layout .odd).rows e (by decide)
    (preserve_zeros fe (by decide) zd) ze
  have evenReady : ZeroMemory f "vsub_13" 73728 :=
    preserve_zeros ff (by decide) (preserve_zeros fe (by decide) (preserve_zeros fd (by decide) zc))
  have zg := FullRotationWords.Query.pack m (layout .pack).rows f (by decide) evenReady zf
  have ran := ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat (rg))))))
  simp only [layout] at ran
  refine ⟨g, pin ran (partition), zg, ?_⟩
  intro r i outside
  exact (fg r i (outside .pack)).trans ((ff r i (outside .odd)).trans
    ((fe r i (outside .evenCross)).trans ((fd r i (outside .oddDirect)).trans
      ((fc r i (outside .even)).trans ((fb r i (outside .oddCross)).trans
        (fa r i (outside .evenDirect)))))))

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end Query

namespace Key

open ReferenceKeyRotationCode

private theorem stage (rest : Algebra Word) (which : Stage) (s : State Word) :
    Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body).drop (layout which).offset |>.take 5)
      s (evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  have trace : Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin trace (source which), frame m (layout which).rows which s⟩

private theorem partition :
    ((body).drop 335).take 5 ++ (((body).drop 340).take 5 ++ (((body).drop 345).take 5 ++
      (((body).drop 350).take 5 ++ (((body).drop 355).take 5 ++ (((body).drop 360).take 5 ++ (((body).drop 365).take 5)))))) =
    ((body).drop 335).take 35 := by
  rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (projected : MemoryAs s "vmm_2" 165888 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (cosWords : FiniteMemory s "vto_copy_14" 18432)
    (sinWords : FiniteMemory s "vto_copy_15" 18432) :
    ∃ t, Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body).drop 335 |>.take 35) s t ∧
      ZeroMemory t "vcat_6" 18432 ∧
      (∀ r i, (∀ which : Stage, r ≠ (layout which).output) → t.mem r i = s.mem r i) := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .evenDirect).rows .evenDirect s).val
  let b := (evaluate m (layout .oddCross).rows .oddCross a).val
  let c := (evaluate m (layout .even).rows .even b).val
  let d := (evaluate m (layout .oddDirect).rows .oddDirect c).val
  let e := (evaluate m (layout .evenCross).rows .evenCross d).val
  let f := (evaluate m (layout .odd).rows .odd e).val
  let g := (evaluate m (layout .pack).rows .pack f).val
  obtain ⟨ra, fa⟩ := stage rest .evenDirect s
  obtain ⟨rb, fb⟩ := stage rest .oddCross a
  obtain ⟨rc, fc⟩ := stage rest .even b
  obtain ⟨rd, fd⟩ := stage rest .oddDirect c
  obtain ⟨re, fe⟩ := stage rest .evenCross d
  obtain ⟨rf, ff⟩ := stage rest .odd e
  obtain ⟨rg, fg⟩ := stage rest .pack f
  have projectionA := preserve fa (r := "vmm_2") (by decide) projected
  have projectionB := preserve fb (r := "vmm_2") (by decide) projectionA
  have projectionC := preserve fc (r := "vmm_2") (by decide) projectionB
  have projectionD := preserve fd (r := "vmm_2") (by decide) projectionC
  have cosA := preserve_finite fa (r := "vto_copy_14") (by decide) cosWords
  have cosB := preserve_finite fb (r := "vto_copy_14") (by decide) cosA
  have cosC := preserve_finite fc (r := "vto_copy_14") (by decide) cosB
  have sinA := preserve_finite fa (r := "vto_copy_15") (by decide) sinWords
  have sinB := preserve_finite fb (r := "vto_copy_15") (by decide) sinA
  have sinC := preserve_finite fc (r := "vto_copy_15") (by decide) sinB
  have sinD := preserve_finite fd (r := "vto_copy_15") (by decide) sinC
  have za := FullRotationWords.Key.evenDirect m (layout .evenDirect).rows s (by decide) projected cosWords
  have zb := FullRotationWords.Key.oddCross m (layout .oddCross).rows a (by decide) projectionA sinA
  have zc := FullRotationWords.Key.even m (layout .even).rows b (by decide)
    (preserve_zeros fb (by decide : "vmul_17" ≠ (layout .oddCross).output) za) zb
  have zd := FullRotationWords.Key.oddDirect m (layout .oddDirect).rows c (by decide) projectionC cosC
  have ze := FullRotationWords.Key.evenCross m (layout .evenCross).rows d (by decide) projectionD sinD
  have zf := FullRotationWords.Key.odd m (layout .odd).rows e (by decide)
    (preserve_zeros fe (by decide) zd) ze
  have evenReady : ZeroMemory f "vsub_14" 9216 :=
    preserve_zeros ff (by decide) (preserve_zeros fe (by decide) (preserve_zeros fd (by decide) zc))
  have zg := FullRotationWords.Key.pack m (layout .pack).rows f (by decide) evenReady zf
  have ran := ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat (rg))))))
  simp only [layout] at ran
  refine ⟨g, pin ran (partition), zg, ?_⟩
  intro r i outside
  exact (fg r i (outside .pack)).trans ((ff r i (outside .odd)).trans
    ((fe r i (outside .evenCross)).trans ((fd r i (outside .oddDirect)).trans
      ((fc r i (outside .even)).trans ((fb r i (outside .oddCross)).trans
        (fa r i (outside .evenDirect)))))))

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullRotationRun
