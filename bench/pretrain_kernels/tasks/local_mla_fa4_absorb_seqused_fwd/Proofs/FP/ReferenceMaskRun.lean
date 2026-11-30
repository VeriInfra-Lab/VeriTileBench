import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceMaskSeed
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceMaskScan
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceMaskTail
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceMaskRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem causal_avoids_segment :
    (ReferenceMaskTail.slice .causal).all (avoids "veq") = Bool.true := by
  decide +kernel

private theorem partition :
    ((body).drop 144).take 16 ++ (((body).drop 160).take 5 ++
      (ReferenceMaskTail.slice .segment ++ (ReferenceMaskTail.slice .causal ++
        (ReferenceMaskTail.slice .gate ++ ReferenceMaskTail.slice .bias)))) =
          ((body).drop 144).take 38 := by
  rfl

private theorem seed_capacity : ReferenceMaskSeed.Capacities 288 limits :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem tail_capacity : ReferenceMaskTail.Capacity 82944 limits :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, Nat.le_refl _⟩

attribute [local irreducible] ReferenceMaskTail.evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest) limits ((body).drop 144 |>.take 38) s t ∧
      MemoryAs t "vwhere" 288 (fun i => bf (if i = 0 then FP.PermutePair.plus16 else FP.FA4MLA.mask16)) ∧
        (∀ i < 82944, t.mem "vwhere" i = bf FP.PermutePair.plus16 ∨ t.mem "vwhere" i = bf FP.FA4MLA.mask16) := by
  let M := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend rest
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive rest
  obtain ⟨a, seedRaw⟩ := ReferenceMaskSeed.execute M 288 s limits (by decide) seed_capacity
  have seed := pin seedRaw (ReferenceMaskSeed.source)
  obtain ⟨b, scanRaw⟩ := ReferenceMaskScan.execute M 288 a limits (by decide +kernel) (by decide +kernel)
  have scan := pin scanRaw (ReferenceMaskScan.source)
  let c := (ReferenceMaskTail.evaluate m 82944 .segment b).val
  let d := (ReferenceMaskTail.evaluate m 82944 .causal c).val
  let e := (ReferenceMaskTail.evaluate m 82944 .gate d).val
  let t := (ReferenceMaskTail.evaluate m 82944 .bias e).val
  have segmentRaw : Trace M limits (ReferenceMaskTail.code 82944 .segment).surfaceBody b c :=
    ⟨(ReferenceMaskTail.evaluate m 82944 .segment b).property,
      ReferenceMaskTail.safe m 82944 .segment b limits tail_capacity⟩
  have causalRaw : Trace M limits (ReferenceMaskTail.code 82944 .causal).surfaceBody c d :=
    ⟨(ReferenceMaskTail.evaluate m 82944 .causal c).property,
      ReferenceMaskTail.safe m 82944 .causal c limits tail_capacity⟩
  have gateRaw : Trace M limits (ReferenceMaskTail.code 82944 .gate).surfaceBody d e :=
    ⟨(ReferenceMaskTail.evaluate m 82944 .gate d).property,
      ReferenceMaskTail.safe m 82944 .gate d limits tail_capacity⟩
  have biasRaw : Trace M limits (ReferenceMaskTail.code 82944 .bias).surfaceBody e t :=
    ⟨(ReferenceMaskTail.evaluate m 82944 .bias e).property,
      ReferenceMaskTail.safe m 82944 .bias e limits tail_capacity⟩
  have rsegment := pin segmentRaw (ReferenceMaskTail.source .segment)
  have rcausal := pin causalRaw (ReferenceMaskTail.source .causal)
  have rgate := pin gateRaw (ReferenceMaskTail.source .gate)
  have rbias := pin biasRaw (ReferenceMaskTail.source .bias)
  have equal := ReferenceMaskTail.segment_zero m 82944 b (by decide)
  have equalD := (preserved M "veq" 0 _ (causal_avoids_segment) c d rcausal.ran).trans equal
  have triangle := ReferenceMaskTail.causal m 82944 c (by decide)
  have mask := ReferenceMaskTail.gate m 82944 d (by decide) equalD triangle
  have words := ReferenceMaskTail.bias m 82944 e (by decide) mask
  exact ⟨t, pin (seed.concat (scan.concat (rsegment.concat (rcausal.concat (rgate.concat rbias)))))
    (partition), words, ReferenceMaskTail.bias_values m 82944 e⟩

#axiomsClean causal_avoids_segment
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceMaskRun
