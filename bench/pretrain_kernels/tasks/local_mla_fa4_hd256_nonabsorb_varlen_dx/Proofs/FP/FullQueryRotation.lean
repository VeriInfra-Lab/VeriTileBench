import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.FullRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionStem
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.FullQueryRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricRun (PreservesOtherRegions preserve)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.original.surfaceBody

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

open local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceQueryRotationCode

private theorem stage (rest : Algebra Word) (which : Stage) (s : State Word) :
    Trace (TrigonometricProfile.backend rest) limits ((body).drop (layout which).offset |>.take 5)
      s (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := TrigonometricProfile.primitive rest
  have trace : Trace (TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin trace (source which), frame m (layout which).rows which s⟩

private theorem partition :
    ((body).drop 296).take 5 ++ (((body).drop 301).take 5 ++ (((body).drop 306).take 5 ++
      (((body).drop 311).take 5 ++ (((body).drop 316).take 5 ++ (((body).drop 321).take 5 ++ (((body).drop 326).take 5)))))) =
    ((body).drop 296).take 35 := by
  rfl

attribute [local irreducible] evaluate local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (projected : MemoryAs s "vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (cosWords : FiniteMemory s "vto_copy_14" 8192)
    (sinWords : FiniteMemory s "vto_copy_15" 8192) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits (body.drop 296 |>.take 35) s t ∧
      ZeroMemory t "vcat_4" 65536 ∧
      (∀ r i, (∀ which : Stage, r ≠ (layout which).output) → t.mem r i = s.mem r i) := by
  let m := TrigonometricProfile.primitive rest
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
  have evenReady : ZeroMemory f "vsub_4" 32768 :=
    preserve_zeros ff (by decide) (preserve_zeros fe (by decide) (preserve_zeros fd (by decide) zc))
  have zg := FullRotationWords.Query.pack m (layout .pack).rows f (by decide) evenReady zf
  have ran := ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat (rg))))))
  simp only [layout] at ran
  refine ⟨g, pin ran partition, zg, ?_⟩
  intro r i outside
  exact (fg r i (outside .pack)).trans ((ff r i (outside .odd)).trans
    ((fe r i (outside .evenCross)).trans ((fd r i (outside .oddDirect)).trans
      ((fc r i (outside .even)).trans ((fb r i (outside .oddCross)).trans
        (fa r i (outside .evenDirect)))))))

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end Query
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.FullQueryRotation
