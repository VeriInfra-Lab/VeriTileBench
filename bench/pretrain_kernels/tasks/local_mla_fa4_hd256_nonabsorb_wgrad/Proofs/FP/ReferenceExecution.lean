import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWrite
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.TailBindings
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightBoundaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceKeyAdjointWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive normalization_backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
attribute [local irreducible] Transfers

private abbrev limit := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_absorb_wgrad.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_wgrad.Kernels.original.surfaceBody
private abbrev sink := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (body : List ComputeStmt) (start count : Nat) := (body.drop start).take count
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def ports : List RegionName :=
  ["vsoftmax", "vto_copy_22", "input1", "vto_copy_6", "vmm_5", "vbmm_2",
   "vmm_3", "vbmm_3", "vto_copy_23", "vsoftmax_backward_data", "vto_copy_24", "vmul_20"]

private theorem capacity (r : RegionName) (seen : r ∈ ports) : former r = limit r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    ports.all (fun p => decide (former p = limit p)) = Bool.true) r seen)

private theorem cast_bounds (M : Algebra Word) : Transfers M former limit (slice donor 313 5) := by
  prove_bound_transfer capacity

private theorem bridge_bounds (M : Algebra Word) : Transfers M former limit (slice donor 318 21) := by
  prove_bound_transfer capacity

private theorem derivative_bounds (M : Algebra Word) : Transfers M former limit (slice donor 339 15) := by
  prove_bound_transfer capacity

private theorem scale_bounds (M : Algebra Word) : Transfers M former limit (slice donor 354 5) := by
  prove_bound_transfer capacity

private theorem middle_source :
    slice donor 313 5 ++ (slice donor 318 21 ++ (slice donor 339 15 ++ slice donor 354 5)) =
      slice body 313 46 := rfl

private theorem softmax_frame :
    (slice donor 313 5 ++ slice donor 318 21).all (avoids "vsoftmax") = Bool.true := by
  decide +kernel

private abbrev absorbSink := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev absorbLimits := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds

private def packPorts : List RegionName := ["vcat_2", "vmul_21", "vbmm_4", "vbmm_2", "vcat_5"]

private theorem pack_capacity (r : RegionName) (used : r ∈ packPorts) :
    absorbLimits r = TailBindings.former r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    packPorts.all (fun p => decide (absorbLimits p = TailBindings.former p)) = Bool.true) r used)

private theorem bound_key (M : Algebra Word) :
    Transfers M absorbLimits TailBindings.former (slice absorbSink 379 4) := by
  prove_bound_transfer pack_capacity

private theorem bound_pack (M : Algebra Word) :
    Transfers M absorbLimits TailBindings.former (slice absorbSink 383 5) := by
  prove_bound_transfer pack_capacity

private theorem output_layout :
    slice sink 379 4 ++ (slice sink 383 5 ++ (slice sink 388 8 ++ sink.drop 396)) = sink.drop 379 := rfl

private theorem complete_layout : slice body 313 46 ++ body.drop 359 = body.drop 313 := rfl

attribute [local irreducible] Kernels.original relabel in
private theorem output (rest : Algebra Word) (s : State Word) (gradient : s.mem "vmul_20" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limit (body.drop 359) s t ∧ t.mem "out" 0 = nan := by
  let names := TailBindings.Original.names
  let seed := relabel names.symm s
  let cfg := withBf16Sums (primitive (withKeyWidth rest))
  have scaled : seed.mem "vmul_21" 0 = nan := by
    calc
      seed.mem "vmul_21" 0 = s.mem "vmul_20" 0 := by
        have source : names.symm.regions "vmul_20" = "vmul_21" := by decide +kernel
        simpa only [seed, source] using relabel_mem names.symm s "vmul_20" 0
      _ = nan := gradient
  obtain ⟨a, adjoint, observed⟩ :=
    local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceKeyAdjointWord.execute cfg seed scaled
  obtain ⟨b, mergeRun, packed⟩ :=
    local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceWeightBoundaryWords.join rest a observed
  obtain ⟨c, projectRun, projected⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjectionWord.execute cfg b packed
  obtain ⟨t, written, seen⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWrite.execute cfg c projected
  have keyRun : Trace (arithmetic rest) TailBindings.former (slice sink 379 4) seed a :=
    ⟨adjoint.ran, trace (arithmetic rest) absorbLimits TailBindings.former _
      (bound_key (arithmetic rest)) seed adjoint.safe⟩
  have packRun : Trace (arithmetic rest) TailBindings.former (slice sink 383 5) a b :=
    ⟨mergeRun.ran, trace (arithmetic rest) absorbLimits TailBindings.former _
      (bound_pack (arithmetic rest)) a mergeRun.safe⟩
  have complete := pin (keyRun.concat (packRun.concat (projectRun.concat written))) output_layout
  exact ⟨relabel names t, TailBindings.Original.transfer (arithmetic rest) s t complete,
    (show (relabel names t).mem "out" 0 = t.mem "out" 0 by
      have written : names.regions "out" = "out" := by decide +kernel
      simpa only [written] using relabel_mem names t "out" 0).trans seen⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : ReferencePrepared.Input s) :
    ∃ t, Trace (arithmetic rest) limit body s t ∧ t.mem "out" 0 = nan := by
  let M := arithmetic rest
  obtain ⟨a, forward, probabilities⟩ :=
    ReferenceForward.execute (literalRest (withBf16Sums (withKeyWidth rest))) s inputs
  have first : Trace M limit (body.take 313) s a := by
    exact Eq.mp (congrArg (fun model => Trace model limit (body.take 313) s a)
      (normalization_backend (withKeyWidth rest))) forward
  obtain ⟨p, cast, _⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast.execute rest a probabilities
  obtain ⟨b, bridge⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceBackwardBridge.execute rest p
  have probability : b.mem "vsoftmax" 0 = fp nan32 :=
    (preserved M "vsoftmax" 0 _ softmax_frame a b (cast.concat bridge).ran).trans (probabilities 0 (by decide))
  obtain ⟨c, derivative, bfGradient⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceSoftmaxAdjoint.execute rest b probability
  obtain ⟨d, scale, scaled⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceTailScale.execute rest c bfGradient
  obtain ⟨t, finish, found⟩ := output rest d scaled
  have safe := append (cast_bounds M) (append (bridge_bounds M)
    (append (derivative_bounds M) (scale_bounds M)))
  have donorRun := cast.concat (bridge.concat (derivative.concat scale))
  have middle : Trace M limit (slice body 313 46) a d :=
    pin ⟨donorRun.ran, trace M former limit _ safe a donorRun.safe⟩ middle_source
  exact ⟨t, concatenate_tail (body := body) first (pin (middle.concat finish) complete_layout), found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferenceExecution
