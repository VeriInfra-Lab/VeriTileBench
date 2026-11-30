import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FrequencyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceFloatPosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceOuter
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAngleGather
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAnglesRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferencePosition

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody

def firstRow (shifted : Bool) (i : Nat) : FP.Value .fp32 :=
  CandidatePosition.firstAngle shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem frequency_avoids_position (shifted : Bool) :
    ((body shifted).drop 88 |>.take 25).all (avoids "vadd_2") = Bool.true := by
  cases shifted <;> decide +kernel

private theorem float_preserves_frequency (shifted : Bool) :
    ((body shifted).drop 113 |>.take 5).all (avoids "vmul_7") = Bool.true := by
  cases shifted <;> decide +kernel

private theorem partition (shifted : Bool) :
    ((body shifted).drop 80).take 4 ++ (SourceLayout.referencePosition shifted ++
      (((body shifted).drop 88).take 25 ++ (((body shifted).drop 113).take 5 ++
        (((body shifted).drop 118).take 4 ++ ((body shifted).drop 122).take 5)))) =
      ((body shifted).drop 80).take 47 := by
  cases shifted <;> rfl

attribute [local irreducible] Index.evaluate Shift.evaluate ReferenceFloatPosition.evaluate
  ReferenceAngleGather.evaluate SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 80 |>.take 47) s t ∧
      MemoryAs t "vcat_1" 64 (fun i => fp (firstRow shifted i)) := by
  let restWithTrig := TrigonometricProfile.withSincos rest
  let m := TrigonometricProfile.backend rest
  let a := (Index.evaluate m 128 s).val
  let b := (Shift.evaluate m 128 (Shift.offset shifted) a).val
  have ia : Trace m limits (Index.code 128).surfaceBody s a :=
    ⟨(Index.evaluate m 128 s).property, Index.safe m 128 s limits (by decide +kernel)⟩
  have sb : Trace m limits (Shift.code 128 (Shift.offset shifted)).surfaceBody a b :=
    ⟨(Shift.evaluate m 128 (Shift.offset shifted) a).property,
      Shift.safe m 128 (Shift.offset shifted) a limits (by decide +kernel) (by decide +kernel)⟩
  have rb : b.mem "vadd_2" 0 = Cell.mk .int (Shift.offset shifted : Int) :=
    Shift.first m 128 shifted a (by decide) (Index.first m 128 s (by decide))
  obtain ⟨c, freqRun, freq⟩ := FrequencyRun.Reference.execute restWithTrig shifted b
  have rc := (preserved m "vadd_2" 0 _ (frequency_avoids_position shifted) b c freqRun.ran).trans rb
  let d := (ReferenceFloatPosition.evaluate m 128 c).val
  have floatRun : Trace m limits (ReferenceFloatPosition.code 128).surfaceBody c d :=
    ⟨(ReferenceFloatPosition.evaluate m 128 c).property,
      ReferenceFloatPosition.safe m 128 c limits (by decide +kernel) (by decide +kernel)⟩
  have floatSource := pin floatRun (ReferenceFloatPosition.source shifted)
  have dPosition := ReferenceFloatPosition.first restWithTrig 128 c (by decide) shifted rc
  have dFreq (f : Fin 32) := (preserved m "vmul_7" f.val _ (float_preserves_frequency shifted) c d
    floatSource.ran).trans (freq f)
  obtain ⟨e, outer, angles⟩ := ReferenceOuter.execute restWithTrig shifted limits d
    (by decide +kernel) (by decide +kernel) (by decide +kernel) dFreq dPosition
  let t := (ReferenceAngleGather.evaluate (TrigonometricProfile.primitive rest) 8192 e).val
  have gather : Trace m limits (ReferenceAngleGather.code 8192).surfaceBody e t :=
    ⟨(ReferenceAngleGather.evaluate (TrigonometricProfile.primitive rest) 8192 e).property,
      ReferenceAngleGather.safe (TrigonometricProfile.primitive rest) 8192 e limits
        (by decide +kernel) (by decide +kernel)⟩
  have first := pin ia (Index.source shifted)
  have second := pin sb (Shift.source shifted)
  have last := pin gather (ReferenceAngleGather.source shifted)
  have trace := first.concat (second.concat (freqRun.concat (floatSource.concat (outer.concat last))))
  refine ⟨t, pin trace (partition shifted), ?_⟩
  exact ReferenceAngleGather.first_row (TrigonometricProfile.primitive rest) 8192 e
    (by decide) (CandidatePosition.firstAngle shifted) angles

#axiomsClean frequency_avoids_position
#axiomsClean float_preserves_frequency
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAnglesRun
