import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MixedSigmoid
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainPrepare
namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch
open StableTopKScratch (Trace Frames SharedWrite Outside)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

abbrev originalScratch : Scratch := {plainScratch Bool.false with weighted := "vmul"}

attribute [local irreducible] plainIsnanRun plainCleanRun in
theorem clean_after_sigmoid_at (rows : Nat) (fits : rows≤32768)
    (rest : Algebra Value32) (d : Scratch) (b : RegionName→Nat) (s : State Value32)
    (isnanBound : 32768≤b d.isnan) (cleanBound : 32768≤b d.clean)
    (nanBound : 1≤b d.nan) (sigmoidBound : 32768≤b d.sigmoid)
    (distinctNan : d.nan≠d.isnan) (distinctSigmoid : d.sigmoid≠d.isnan)
    (quiet : (s.mem d.nan 0).read .real=FP.Value.qNaN .fp32) :
    ∃ t, Trace (selected rest) b ((plainIsnanWidth rows d).surfaceBody ++ (plainCleanWidth rows d).surfaceBody) s t ∧
      Frames [(d.isnan,rows),(d.clean,rows)] s t ∧
      (∀ i : Fin rows, (t.mem d.clean i.val).read .real=canonicalNaN ((s.mem d.sigmoid i.val).read .real)) := by
  let flags := plainIsnanRun rows (backend rest) numberEq numberLt d s
  let result := plainCleanRun rows (backend rest) numberEq numberLt d flags.val
  have first : Trace (selected rest) b (plainIsnanWidth rows d).surfaceBody s flags.val :=
    ⟨flags.property,plainIsnan_safe rows fits (backend rest) numberEq numberLt d s b
      (fits.trans isnanBound) sigmoidBound⟩
  have second : Trace (selected rest) b (plainCleanWidth rows d).surfaceBody flags.val result.val :=
    ⟨result.property,plainClean_safe rows fits (backend rest) numberEq numberLt d flags.val b
      (fits.trans cleanBound) isnanBound nanBound sigmoidBound⟩
  have sameSigmoid (i : Nat) : flags.val.mem d.sigmoid i = s.mem d.sigmoid i :=
    plainIsnan_frame rows (backend rest) numberEq numberLt d s d.sigmoid i (Or.inl distinctSigmoid)
  have workQuiet : (flags.val.mem d.nan 0).read .real=FP.Value.qNaN .fp32 := by
    rw [plainIsnan_frame rows (backend rest) numberEq numberLt d s d.nan 0 (Or.inl distinctNan)]
    exact quiet
  refine ⟨result.val,first.concat second,?_,?_⟩
  · intro r i exterior
    rw [plainClean_frame rows (backend rest) numberEq numberLt d flags.val r i (exterior (d.clean,rows) (by simp)),
      plainIsnan_frame rows (backend rest) numberEq numberLt d s r i (exterior (d.isnan,rows) (by simp))]
  · intro i
    have flag : (flags.val.mem d.isnan i.val).read .bool =
        !numberEq ((flags.val.mem d.sigmoid i.val).read .real) ((flags.val.mem d.sigmoid i.val).read .real) := by
      rw [sameSigmoid i.val, original_nan_flag rows fits rest d s i]
      rfl
    change ((plainCleanRun rows (backend rest) numberEq numberLt d flags.val).val.mem d.clean i.val).read .real = _
    rw [original_clean_word rows fits rest d flags.val i flag workQuiet, sameSigmoid i.val]
    rfl

theorem clean_after_sigmoid (rest : Algebra Value32) (d : Scratch) (b : RegionName→Nat) (s : State Value32)
    (bounds : Bounds Bool.false d b)
    (distinctNan : d.nan≠d.isnan) (distinctSigmoid : d.sigmoid≠d.isnan)
    (quiet : (s.mem d.nan 0).read .real=FP.Value.qNaN .fp32) :
    ∃ t, Trace (selected rest) b ((plainIsnan d).surfaceBody ++ (plainClean d).surfaceBody) s t ∧
      Frames [(d.isnan,32768),(d.clean,32768)] s t ∧
      (∀ i : Fin 32768, (t.mem d.clean i.val).read .real=canonicalNaN ((s.mem d.sigmoid i.val).read .real)) := by
  simpa only [← plainIsnan_source,← plainClean_source] using
    clean_after_sigmoid_at 32768 (Nat.le_refl _) rest d b s
      (bounds .isnan (by decide)) (bounds .clean (by decide))
      (bounds .nan (by decide)) (bounds .sigmoid (by decide)) distinctNan distinctSigmoid quiet

structure Preparation (rest : Algebra Value32) (b : RegionName→Nat) (initial s t : State Value32) : Prop where
  reference : Trace (selected rest) b (plainPrepareCode originalScratch) initial s
  candidate : Trace (selected rest) b (fusedSigmoid fusedScratch).surfaceBody initial t
  plainScores : Agree 32768 s t originalScratch.sigmoid fusedScratch.sigmoid
  cleanScores : ∀ i : Fin 32768, (s.mem originalScratch.clean i.val).read .real =
    canonicalNaN ((t.mem fusedScratch.sigmoid i.val).read .real)
  referenceFrame : Frames [(originalScratch.nan,1),(originalScratch.sigmoid,32768),
    (originalScratch.isnan,32768),(originalScratch.clean,32768)] initial s
  candidateFrame : Frames [(fusedScratch.sigmoid,32768)] initial t

attribute [local irreducible] plainNanRun in
theorem prepare (rest : Algebra Value32) (b : RegionName→Nat) (initial : State Value32)
    (lb : Bounds Bool.false originalScratch b) (rb : Bounds Bool.false fusedScratch b) :
    ∃ s t, Preparation rest b initial s t := by
  let nan := plainNanRun (selected rest) originalScratch initial
  have tr : Trace (selected rest) b (plainNan originalScratch).surfaceBody initial nan.val :=
    ⟨nan.property,plainNan_safe (selected rest) originalScratch initial b (lb .nan (by decide))⟩
  obtain ⟨sig⟩ := mixedSigmoid_pair (backend rest) numberEq numberLt originalScratch fusedScratch b lb rb nan.val initial
    (fun i => plainNan_frame (selected rest) originalScratch initial "input0" i.val (Or.inl (by decide)))
  have quiet : (sig.left.mem originalScratch.nan 0).read .real=FP.Value.qNaN .fp32 := by
    rw [sig.leftFrame originalScratch.nan 0 (by simp [Outside,originalScratch,plainScratch]),
      quiet_literal rest originalScratch initial]
    rfl
  obtain ⟨s,cleaned,frame,normalized⟩ :=
    clean_after_sigmoid rest originalScratch b sig.left lb (by decide) (by decide) quiet
  refine ⟨s,sig.right,tr.concat (sig.leftTrace.concat cleaned),sig.rightTrace,?_,?_,?_,sig.rightFrame⟩
  · intro i
    rw [frame originalScratch.sigmoid i.val (by simp [Outside,originalScratch,plainScratch])]
    exact sig.writeAgreement i
  · intro i
    rw [normalized i,sig.writeAgreement i]
  · intro r i outer
    rw [frame r i (by intro x hit; apply outer x; simp at hit ⊢; tauto),
      sig.leftFrame r i (by intro x hit; apply outer x; simp at hit ⊢; tauto)]
    exact plainNan_frame (selected rest) originalScratch initial r i (outer (originalScratch.nan,1) (by simp))

#axiomsClean clean_after_sigmoid
#axiomsClean prepare
end
end VeriTile.Triton.FP.FusedRoute.Exact
