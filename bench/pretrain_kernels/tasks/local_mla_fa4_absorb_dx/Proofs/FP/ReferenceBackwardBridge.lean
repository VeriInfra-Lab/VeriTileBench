import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceBackwardBridge

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] Transfers List.finRange TileShape.allIndices

private abbrev body := Kernels.original.surfaceBody
private abbrev donor := local_mla_fa4_absorb_sink_dsink.SourceLayout.original
private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev limits := WitnessBounds.bounds
private abbrev slice (program : List ComputeStmt) (start count : Nat) := (program.drop start).take count

private def projectionNames : Renaming :=
  let pairs : List (RegName × RegName) :=
    [("r62_row", "r60_row"), ("r62_col", "r60_col"), ("r62_lane", "r60_lane"),
      ("r62_left", "r60_left"), ("r62_right", "r60_right"), ("r62_value", "r60_value")]
  Renaming.registerOnly (pairs.foldl (fun acc p => acc.trans (Equiv.swap p.1 p.2)) (Equiv.refl _))

private def scoreNames : Renaming :=
  let pairs : List (RegName × RegName) :=
    [("r63_row", "r62_row"), ("r63_col", "r62_col"), ("r63_lane", "r62_lane"),
      ("r63_left", "r62_left"), ("r63_right", "r62_right"), ("r63_value", "r62_value"),
      ("r63_group", "r62_group")]
  ⟨pairs.foldl (fun acc p => acc.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    Equiv.swap ("vbmm_2" : RegionName) "vbmm_3"⟩

private theorem projection_source :
    ProgramCorrespondence projectionNames (slice donor 328 8) (slice body 318 8) := by
  prove_reduction_correspondence

private theorem score_source :
    ProgramCorrespondence scoreNames (slice donor 336 4) (slice body 330 4) := by
  prove_reduction_correspondence

private def projectionPorts : List RegionName := ["input1", "vto_copy_6", "vmm_5"]
private def scorePorts : List RegionName := ["vmm_5", "vmm_3", "vbmm_2"]

private theorem projection_capacity (r : RegionName) (present : r ∈ projectionPorts) :
    former r = sourceBounds projectionNames limits r := by
  have checked : projectionPorts.all (fun p => decide (former p = sourceBounds projectionNames limits p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem score_capacity (r : RegionName) (present : r ∈ scorePorts) :
    former r = sourceBounds scoreNames limits r := by
  have checked : scorePorts.all (fun p => decide (former p = sourceBounds scoreNames limits p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem projection_bound (M : Algebra Word) :
    Transfers M former (sourceBounds projectionNames limits) (slice donor 328 8) := by
  prove_bound_transfer projection_capacity

private theorem score_bound (M : Algebra Word) :
    Transfers M former (sourceBounds scoreNames limits) (slice donor 336 4) := by
  prove_bound_transfer score_capacity

private theorem transfer (M : Algebra Word) (n : Renaming) {src dst : List ComputeStmt} {s t : State Word}
    (binding : ProgramCorrespondence n src dst) (bounded : Transfers M former (sourceBounds n limits) src)
    (old : Trace M former src (relabel n.symm s) t) : Trace M limits dst s (relabel n t) :=
  binding.transfer_trace M limits s t old.ran (trace M former (sourceBounds n limits) src bounded _ old.safe)

attribute [local irreducible] relabel Kernels.original in
private theorem project (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice body 318 8) s t := by
  obtain ⟨t, ran⟩ := local_mla_fa4_absorb_sink_dsink.ReferenceGradientProjection.execute (withBf16Sums (primitive (withKeyWidth rest)))
    (relabel projectionNames.symm s)
  exact ⟨relabel projectionNames t, transfer (arithmetic rest) projectionNames projection_source
    (projection_bound _) ran⟩

attribute [local irreducible] relabel Kernels.original in
private theorem score (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice body 330 4) s t := by
  obtain ⟨t, ran⟩ := local_mla_fa4_absorb_sink_dsink.ReferenceGradientDot.execute (withBf16Sums (primitive (withKeyWidth rest)))
    (relabel scoreNames.symm s)
  exact ⟨relabel scoreNames t, transfer (arithmetic rest) scoreNames score_source (score_bound _) ran⟩

private def widthCode (rows : Nat) : ComputeKernel :=
  let vbmm_3 : RegionName := "vbmm_3"
  let vto_copy_22 : RegionName := "vto_copy_22"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(vbmm_3) + ((((r63_z / $(131072)) % $(2)) * $(131072)) + (((r63_z / $(16384)) % $(8)) * $(16384)) + (((r63_z / $(128)) % $(128)) * $(128)) + (r63_z % $(128))), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(vto_copy_22) + r63_z, r63_value)
  }

private theorem width_source : (widthCode 262144).surfaceBody = slice body 334 5 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (widthCode rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [widthCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
    numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem width_safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (readFit : 262144 ≤ b "vbmm_3") (outFit : rows ≤ b "vto_copy_22") :
    Safety.traceSafeList (arithmetic rest) b (widthCode rows).surfaceBody s := by
  simp [widthCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
    numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim,
    ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first | exact i.isLt.trans_le outFit | exact Nat.lt_of_lt_of_le (by omega) readFit

attribute [local irreducible] evaluate Kernels.original in
private theorem widen (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice body 334 5) s t := by
  let t := evaluate rest 262144 s
  exact ⟨t.val, pin ⟨t.property, width_safe rest 262144 s limits (by decide +kernel) (by decide +kernel)⟩ width_source⟩

private theorem partition :
    slice body 318 8 ++ (slice body 326 4 ++ (slice body 330 4 ++ slice body 334 5)) = slice body 318 21 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice body 318 21) s t := by
  obtain ⟨a, projected⟩ := project rest s
  obtain ⟨b, valueRun⟩ := ReferenceValueAdjoint.execute (withBf16Sums (primitive (withKeyWidth rest))) a
  obtain ⟨c, scores⟩ := score rest b
  obtain ⟨t, widened⟩ := widen rest c
  exact ⟨t, pin (projected.concat (valueRun.concat (scores.concat widened))) partition⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceBackwardBridge
