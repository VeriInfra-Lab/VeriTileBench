import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullRotationRun

open VeriTile Triton FP.Structural
open local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open TrigonometricRun (PreservesOtherRegions preserve)
open CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (negate_positive_zero)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem preserve_zeros {s t : State Word} {output r : RegionName} {size : Nat}
    (frame : PreservesOtherRegions output s t) (outside : r ≠ output)
    (zeros : ZeroMemory s r size) : ZeroMemory t r size := by
  intro i hi
  obtain ⟨sign, word⟩ := zeros i hi
  exact ⟨sign, (frame r i outside).trans word⟩

namespace Query

open CandidateQueryRotationCode

private theorem stage (rest : Algebra Word) (shifted : Bool) (which : Stage) (s : State Word) :
    Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop (layout which).offset |>.take 5)
      s (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := TrigonometricProfile.primitive rest
  have checked : Trace (TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin checked (source shifted which), frame m (layout which).rows which s⟩

private theorem partition (shifted : Bool) :
    ((body shifted).drop 236).take 5 ++ (((body shifted).drop 241).take 5 ++
      (((body shifted).drop 246).take 5 ++ (((body shifted).drop 251).take 5 ++
        ((body shifted).drop 256).take 5))) = ((body shifted).drop 236).take 25 := by
  cases shifted <;> rfl

attribute [local irreducible] evaluate SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (projected : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_24" 8192 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_25" 8192 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 8192, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 8192, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 236 |>.take 25) s t ∧
      ZeroMemory t "candidate_vadd_5" 65536 := by
  let m := TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .odd).rows .odd s).val
  let b := (evaluate m (layout .exchange).rows .exchange a).val
  let c := (evaluate m (layout .direct).rows .direct b).val
  let d := (evaluate m (layout .cross).rows .cross c).val
  let t := (evaluate m (layout .sum).rows .sum d).val
  obtain ⟨ra, fa⟩ := stage rest shifted .odd s
  obtain ⟨rb, fb⟩ := stage rest shifted .exchange a
  obtain ⟨rc, fc⟩ := stage rest shifted .direct b
  obtain ⟨rd, fd⟩ := stage rest shifted .cross c
  obtain ⟨rt, _⟩ := stage rest shifted .sum d
  have negative := FullRotationWords.Query.odd m (layout .odd).rows s (by decide)
    (negate_positive_zero (TrigonometricProfile.withSincos rest)) projected
  have projectedA := preserve fa (r := "candidate_vmm_1") (by decide) projected
  have projectedB := preserve fb (r := "candidate_vmm_1") (by decide) projectedA
  have exchanged := FullRotationWords.Query.exchange m (layout .exchange).rows a (by decide) negative projectedA
  have cosReady := preserve fb (r := "candidate_vto_copy_24") (by decide)
    (preserve fa (r := "candidate_vto_copy_24") (by decide) cosWords)
  have zerosC := FullRotationWords.Query.direct m (layout .direct).rows b (by decide)
    projectedB cosine cosReady cosFinite
  have sinReady := preserve fc (r := "candidate_vto_copy_25") (by decide)
    (preserve fb (r := "candidate_vto_copy_25") (by decide)
      (preserve fa (r := "candidate_vto_copy_25") (by decide) sinWords))
  have exchangeC := preserve fc (r := "candidate_vstack") (by decide) exchanged
  have zerosD := FullRotationWords.Query.cross m (layout .cross).rows c (by decide)
    exchangeC sine sinReady sinFinite
  have directD := preserve_zeros fd (by decide) zerosC
  have last := FullRotationWords.Query.sum m (layout .sum).rows d (by decide) directD zerosD
  exact ⟨t, pin (ra.concat (rb.concat (rc.concat (rd.concat rt)))) (partition shifted), last⟩

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end Query

namespace Key

open CandidateKeyRotationCode

private theorem stage (rest : Algebra Word) (shifted : Bool) (which : Stage) (s : State Word) :
    Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop (layout which).offset |>.take 5)
      s (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := TrigonometricProfile.primitive rest
  have checked : Trace (TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
      s (evaluate m (layout which).rows which s).val :=
    ⟨(evaluate m (layout which).rows which s).property,
      safe m (layout which).rows which s limits (Nat.le_refl _)
        (by cases which <;> decide +kernel) (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)⟩
  exact ⟨pin checked (source shifted which), frame m (layout which).rows which s⟩

private theorem partition (shifted : Bool) :
    ((body shifted).drop 286).take 5 ++ (((body shifted).drop 291).take 5 ++
      (((body shifted).drop 296).take 5 ++ (((body shifted).drop 301).take 5 ++
        ((body shifted).drop 306).take 5))) = ((body shifted).drop 286).take 25 := by
  cases shifted <;> rfl

attribute [local irreducible] evaluate SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (projected : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_26" 8192 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_27" 8192 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 8192, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 8192, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 286 |>.take 25) s t ∧
      ZeroMemory t "candidate_vadd_6" 8192 := by
  let m := TrigonometricProfile.primitive rest
  let a := (evaluate m (layout .odd).rows .odd s).val
  let b := (evaluate m (layout .exchange).rows .exchange a).val
  let c := (evaluate m (layout .direct).rows .direct b).val
  let d := (evaluate m (layout .cross).rows .cross c).val
  let t := (evaluate m (layout .sum).rows .sum d).val
  obtain ⟨ra, fa⟩ := stage rest shifted .odd s
  obtain ⟨rb, fb⟩ := stage rest shifted .exchange a
  obtain ⟨rc, fc⟩ := stage rest shifted .direct b
  obtain ⟨rd, fd⟩ := stage rest shifted .cross c
  obtain ⟨rt, _⟩ := stage rest shifted .sum d
  have negative := FullRotationWords.Key.odd m (layout .odd).rows s (by decide)
    (negate_positive_zero (TrigonometricProfile.withSincos rest)) projected
  have projectedA := preserve fa (r := "candidate_vmm_2") (by decide) projected
  have projectedB := preserve fb (r := "candidate_vmm_2") (by decide) projectedA
  have exchanged := FullRotationWords.Key.exchange m (layout .exchange).rows a (by decide) negative projectedA
  have cosReady := preserve fb (r := "candidate_vto_copy_26") (by decide)
    (preserve fa (r := "candidate_vto_copy_26") (by decide) cosWords)
  have zerosC := FullRotationWords.Key.direct m (layout .direct).rows b (by decide)
    projectedB cosine cosReady cosFinite
  have sinReady := preserve fc (r := "candidate_vto_copy_27") (by decide)
    (preserve fb (r := "candidate_vto_copy_27") (by decide)
      (preserve fa (r := "candidate_vto_copy_27") (by decide) sinWords))
  have exchangeC := preserve fc (r := "candidate_vstack_1") (by decide) exchanged
  have zerosD := FullRotationWords.Key.cross m (layout .cross).rows c (by decide)
    exchangeC sine sinReady sinFinite
  have directD := preserve_zeros fd (by decide) zerosC
  have last := FullRotationWords.Key.sum m (layout .sum).rows d (by decide) directD zerosD
  exact ⟨t, pin (ra.concat (rb.concat (rc.concat (rd.concat rt)))) (partition shifted), last⟩

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end Key

#axiomsClean preserve_zeros

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullRotationRun
