import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricRun (PreservesOtherRegions preserve)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (negate_positive_zero)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

private abbrev limits := BufferBounds.bounds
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


open CandidateKeyRotationCode

private theorem stage (rest : Algebra Word) (shifted : Bool) (which : Stage) (s : State Word) :
    Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body shifted).drop (layout which).offset |>.take 5)
      s (evaluate (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val ∧
    PreservesOtherRegions (layout which).output s
      (evaluate (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest) (layout which).rows which s).val := by
  let m := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  have checked : Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits (code (layout which).rows which).surfaceBody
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
    (projected : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_26" 64 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_27" 64 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 64, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 64, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body shifted).drop 286 |>.take 25) s t ∧
      ZeroMemory t "candidate_vadd_6" 64 := by
  let m := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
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
  have negative := CandidateKeyRotationWords.odd m (layout .odd).rows s (by decide)
    (negate_positive_zero (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos rest)) projected
  have projectedA := preserve fa (r := "candidate_vmm_2") (by decide) projected
  have projectedB := preserve fb (r := "candidate_vmm_2") (by decide) projectedA
  have exchanged := CandidateKeyRotationWords.exchange m (layout .exchange).rows a (by decide) negative projectedA
  have cosReady := preserve fb (r := "candidate_vto_copy_26") (by decide)
    (preserve fa (r := "candidate_vto_copy_26") (by decide) cosWords)
  have zerosC := CandidateKeyRotationWords.direct m (layout .direct).rows b (by decide)
    projectedB cosine cosReady cosFinite
  have sinReady := preserve fc (r := "candidate_vto_copy_27") (by decide)
    (preserve fb (r := "candidate_vto_copy_27") (by decide)
      (preserve fa (r := "candidate_vto_copy_27") (by decide) sinWords))
  have exchangeC := preserve fc (r := "candidate_vstack_1") (by decide) exchanged
  have zerosD := CandidateKeyRotationWords.cross m (layout .cross).rows c (by decide)
    exchangeC sine sinReady sinFinite
  have directD := preserve_zeros fd (by decide) zerosC
  have last := CandidateKeyRotationWords.sum m (layout .sum).rows d (by decide) directD zerosD
  exact ⟨t, pin (ra.concat (rb.concat (rc.concat (rd.concat rt)))) (partition shifted), last⟩

#axiomsClean stage
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotation
