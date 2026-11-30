import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskSeed
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskScan
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskTail
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceMaskTransfer

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev limits := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody
private abbrev dest := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.referenceBody
private theorem same :
    ((body Bool.false).drop 157).take 38 = ((dest Bool.false).drop 157).take 38 := rfl

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem causal_avoids_segment (shifted : Bool) :
    (ReferenceMaskTail.slice shifted .causal).all (avoids "veq") = Bool.true := by
  cases shifted <;> decide +kernel

private theorem partition (shifted : Bool) :
    ((body shifted).drop 157).take 16 ++ (((body shifted).drop 173).take 5 ++
      (ReferenceMaskTail.slice shifted .segment ++ (ReferenceMaskTail.slice shifted .causal ++
        (ReferenceMaskTail.slice shifted .gate ++ ReferenceMaskTail.slice shifted .bias)))) =
          ((body shifted).drop 157).take 38 := by
  cases shifted <;> rfl

private theorem seed_capacity : ReferenceMaskSeed.Capacities 128 limits :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem tail_capacity : ReferenceMaskTail.Capacity 16384 limits :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

attribute [local irreducible] ReferenceMaskTail.evaluate SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((dest Bool.false).drop 157 |>.take 38) s t ∧
      MemoryAs t "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  let M := TrigonometricProfile.backend rest
  let m := TrigonometricProfile.primitive rest
  obtain ⟨a, seedRaw⟩ := ReferenceMaskSeed.execute M 128 s limits (by decide) seed_capacity
  have seed := pin seedRaw (ReferenceMaskSeed.source Bool.false)
  obtain ⟨b, scanRaw⟩ := ReferenceMaskScan.execute M 128 a limits (by decide +kernel) (by decide +kernel)
  have scan := pin scanRaw (ReferenceMaskScan.source Bool.false)
  let c := (ReferenceMaskTail.evaluate m 16384 .segment b).val
  let d := (ReferenceMaskTail.evaluate m 16384 .causal c).val
  let e := (ReferenceMaskTail.evaluate m 16384 .gate d).val
  let t := (ReferenceMaskTail.evaluate m 16384 .bias e).val
  have segmentRaw : Trace M limits (ReferenceMaskTail.code 16384 .segment).surfaceBody b c :=
    ⟨(ReferenceMaskTail.evaluate m 16384 .segment b).property,
      ReferenceMaskTail.safe m 16384 .segment b limits tail_capacity⟩
  have causalRaw : Trace M limits (ReferenceMaskTail.code 16384 .causal).surfaceBody c d :=
    ⟨(ReferenceMaskTail.evaluate m 16384 .causal c).property,
      ReferenceMaskTail.safe m 16384 .causal c limits tail_capacity⟩
  have gateRaw : Trace M limits (ReferenceMaskTail.code 16384 .gate).surfaceBody d e :=
    ⟨(ReferenceMaskTail.evaluate m 16384 .gate d).property,
      ReferenceMaskTail.safe m 16384 .gate d limits tail_capacity⟩
  have biasRaw : Trace M limits (ReferenceMaskTail.code 16384 .bias).surfaceBody e t :=
    ⟨(ReferenceMaskTail.evaluate m 16384 .bias e).property,
      ReferenceMaskTail.safe m 16384 .bias e limits tail_capacity⟩
  have rsegment := pin segmentRaw (ReferenceMaskTail.source Bool.false .segment)
  have rcausal := pin causalRaw (ReferenceMaskTail.source Bool.false .causal)
  have rgate := pin gateRaw (ReferenceMaskTail.source Bool.false .gate)
  have rbias := pin biasRaw (ReferenceMaskTail.source Bool.false .bias)
  have equal := ReferenceMaskTail.segment_zero m 16384 b (by decide)
  have equalD := (preserved M "veq" 0 _ (causal_avoids_segment Bool.false) c d rcausal.ran).trans equal
  have triangle := ReferenceMaskTail.causal m 16384 c (by decide)
  have mask := ReferenceMaskTail.gate m 16384 d (by decide) equalD triangle
  have words := ReferenceMaskTail.bias m 16384 e (by decide) mask
  exact ⟨t, pin (seed.concat (scan.concat (rsegment.concat (rcausal.concat (rgate.concat rbias)))))
    ((partition Bool.false).trans same), words⟩

#axiomsClean causal_avoids_segment
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceMaskTransfer
