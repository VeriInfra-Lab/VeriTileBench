import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceRotationRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open TrigonometricRun (PreservesOtherRegions preserve)
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem preserve_zeros {s t : State Word} {output r : RegionName} {size : Nat}
    (frame : PreservesOtherRegions output s t) (outside : r ≠ output)
    (zeros : ZeroMemory s r size) : ZeroMemory t r size := by
  intro i hi
  obtain ⟨sign, word⟩ := zeros i hi
  exact ⟨sign, (frame r i outside).trans word⟩

#axiomsClean pin
#axiomsClean preserve_zeros


namespace Query

open ReferenceQueryRotationCode

private theorem stage (rest : Algebra Word) (shifted : Bool) (which : Stage) (s : State Word) :
    Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop (layout which).offset |>.take 5)
      s (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := TrigonometricProfile.primitive rest
  have trace : Trace (TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin trace (source shifted which), frame m (layout which).rows which s⟩

private theorem partition (shifted : Bool) :
    ((body shifted).drop 309).take 5 ++ (((body shifted).drop 314).take 5 ++ (((body shifted).drop 319).take 5 ++
      (((body shifted).drop 324).take 5 ++ (((body shifted).drop 329).take 5 ++ (((body shifted).drop 334).take 5 ++ (((body shifted).drop 339).take 5)))))) =
    ((body shifted).drop 309).take 35 := by
  cases shifted <;> rfl

attribute [local irreducible] evaluate SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (projected : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 309 |>.take 35) s t ∧
      ZeroMemory t "vcat_5" 64 ∧
      (∀ r i, (∀ which : Stage, r ≠ (layout which).output) → t.mem r i = s.mem r i) := by
  let m := TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .evenDirect).rows .evenDirect s).val
  let b := (evaluate m (layout .oddCross).rows .oddCross a).val
  let c := (evaluate m (layout .even).rows .even b).val
  let d := (evaluate m (layout .oddDirect).rows .oddDirect c).val
  let e := (evaluate m (layout .evenCross).rows .evenCross d).val
  let f := (evaluate m (layout .odd).rows .odd e).val
  let g := (evaluate m (layout .pack).rows .pack f).val
  obtain ⟨ra, fa⟩ := stage rest shifted .evenDirect s
  obtain ⟨rb, fb⟩ := stage rest shifted .oddCross a
  obtain ⟨rc, fc⟩ := stage rest shifted .even b
  obtain ⟨rd, fd⟩ := stage rest shifted .oddDirect c
  obtain ⟨re, fe⟩ := stage rest shifted .evenCross d
  obtain ⟨rf, ff⟩ := stage rest shifted .odd e
  obtain ⟨rg, fg⟩ := stage rest shifted .pack f
  have projectionA := preserve fa (r := "vmm_1") (by decide) projected
  have projectionB := preserve fb (r := "vmm_1") (by decide) projectionA
  have projectionC := preserve fc (r := "vmm_1") (by decide) projectionB
  have projectionD := preserve fd (r := "vmm_1") (by decide) projectionC
  have cosA := preserve fa (r := "vto_copy_17") (by decide) cosWords
  have cosB := preserve fb (r := "vto_copy_17") (by decide) cosA
  have cosC := preserve fc (r := "vto_copy_17") (by decide) cosB
  have sinA := preserve fa (r := "vto_copy_18") (by decide) sinWords
  have sinB := preserve fb (r := "vto_copy_18") (by decide) sinA
  have sinC := preserve fc (r := "vto_copy_18") (by decide) sinB
  have sinD := preserve fd (r := "vto_copy_18") (by decide) sinC
  have za := ReferenceRotationWords.Query.evenDirect m (layout .evenDirect).rows s (by decide) projected cosine cosWords cosFinite
  have zb := ReferenceRotationWords.Query.oddCross m (layout .oddCross).rows a (by decide) projectionA sine sinA sinFinite
  have zc := ReferenceRotationWords.Query.even m (layout .even).rows b (by decide)
    (preserve_zeros fb (by decide : "vmul_17" ≠ (layout .oddCross).output) za) zb
  have zd := ReferenceRotationWords.Query.oddDirect m (layout .oddDirect).rows c (by decide) projectionC cosine cosC cosFinite
  have ze := ReferenceRotationWords.Query.evenCross m (layout .evenCross).rows d (by decide) projectionD sine sinD sinFinite
  have zf := ReferenceRotationWords.Query.odd m (layout .odd).rows e (by decide)
    (preserve_zeros fe (by decide) zd) ze
  have evenReady : ZeroMemory f "vsub_4" 32 :=
    preserve_zeros ff (by decide) (preserve_zeros fe (by decide) (preserve_zeros fd (by decide) zc))
  have zg := ReferenceRotationWords.Query.pack m (layout .pack).rows f (by decide) evenReady zf
  have ran := ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat (rg))))))
  simp only [layout] at ran
  refine ⟨g, pin ran (partition shifted), zg, ?_⟩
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

private theorem stage (rest : Algebra Word) (shifted : Bool) (which : Stage) (s : State Word) :
    Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop (layout which).offset |>.take 5)
      s (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := TrigonometricProfile.primitive rest
  have trace : Trace (TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin trace (source shifted which), frame m (layout which).rows which s⟩

private theorem partition (shifted : Bool) :
    ((body shifted).drop 344).take 5 ++ (((body shifted).drop 349).take 5 ++ (((body shifted).drop 354).take 5 ++
      (((body shifted).drop 359).take 5 ++ (((body shifted).drop 364).take 5 ++ (((body shifted).drop 369).take 5 ++ (((body shifted).drop 374).take 5)))))) =
    ((body shifted).drop 344).take 35 := by
  cases shifted <;> rfl

attribute [local irreducible] evaluate SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (projected : MemoryAs s "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 344 |>.take 35) s t ∧
      ZeroMemory t "vcat_6" 64 ∧
      (∀ r i, (∀ which : Stage, r ≠ (layout which).output) → t.mem r i = s.mem r i) := by
  let m := TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .evenDirect).rows .evenDirect s).val
  let b := (evaluate m (layout .oddCross).rows .oddCross a).val
  let c := (evaluate m (layout .even).rows .even b).val
  let d := (evaluate m (layout .oddDirect).rows .oddDirect c).val
  let e := (evaluate m (layout .evenCross).rows .evenCross d).val
  let f := (evaluate m (layout .odd).rows .odd e).val
  let g := (evaluate m (layout .pack).rows .pack f).val
  obtain ⟨ra, fa⟩ := stage rest shifted .evenDirect s
  obtain ⟨rb, fb⟩ := stage rest shifted .oddCross a
  obtain ⟨rc, fc⟩ := stage rest shifted .even b
  obtain ⟨rd, fd⟩ := stage rest shifted .oddDirect c
  obtain ⟨re, fe⟩ := stage rest shifted .evenCross d
  obtain ⟨rf, ff⟩ := stage rest shifted .odd e
  obtain ⟨rg, fg⟩ := stage rest shifted .pack f
  have projectionA := preserve fa (r := "vmm_2") (by decide) projected
  have projectionB := preserve fb (r := "vmm_2") (by decide) projectionA
  have projectionC := preserve fc (r := "vmm_2") (by decide) projectionB
  have projectionD := preserve fd (r := "vmm_2") (by decide) projectionC
  have cosA := preserve fa (r := "vto_copy_17") (by decide) cosWords
  have cosB := preserve fb (r := "vto_copy_17") (by decide) cosA
  have cosC := preserve fc (r := "vto_copy_17") (by decide) cosB
  have sinA := preserve fa (r := "vto_copy_18") (by decide) sinWords
  have sinB := preserve fb (r := "vto_copy_18") (by decide) sinA
  have sinC := preserve fc (r := "vto_copy_18") (by decide) sinB
  have sinD := preserve fd (r := "vto_copy_18") (by decide) sinC
  have za := ReferenceRotationWords.Key.evenDirect m (layout .evenDirect).rows s (by decide) projected cosine cosWords cosFinite
  have zb := ReferenceRotationWords.Key.oddCross m (layout .oddCross).rows a (by decide) projectionA sine sinA sinFinite
  have zc := ReferenceRotationWords.Key.even m (layout .even).rows b (by decide)
    (preserve_zeros fb (by decide : "vmul_21" ≠ (layout .oddCross).output) za) zb
  have zd := ReferenceRotationWords.Key.oddDirect m (layout .oddDirect).rows c (by decide) projectionC cosine cosC cosFinite
  have ze := ReferenceRotationWords.Key.evenCross m (layout .evenCross).rows d (by decide) projectionD sine sinD sinFinite
  have zf := ReferenceRotationWords.Key.odd m (layout .odd).rows e (by decide)
    (preserve_zeros fe (by decide) zd) ze
  have evenReady : ZeroMemory f "vsub_5" 32 :=
    preserve_zeros ff (by decide) (preserve_zeros fe (by decide) (preserve_zeros fd (by decide) zc))
  have zg := ReferenceRotationWords.Key.pack m (layout .pack).rows f (by decide) evenReady zf
  have ran := ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat (rg))))))
  simp only [layout] at ran
  refine ⟨g, pin ran (partition shifted), zg, ?_⟩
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceRotationRun
