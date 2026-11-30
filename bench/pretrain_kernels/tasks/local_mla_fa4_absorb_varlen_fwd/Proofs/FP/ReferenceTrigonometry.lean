import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTrig
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.PositionGather
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 17000000

private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset width : Nat) := (body.drop offset).take width
abbrev cosine := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.cosine zero32
abbrev sine := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.sine zero32
abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x

private theorem layout :
    slice 109 5 ++ (slice 114 5 ++ (slice 119 5 ++ (slice 124 5 ++ (slice 129 5 ++
      (slice 134 5 ++ slice 139 5))))) = slice 109 35 := rfl

private theorem keep_position {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (ran : Trace M bounds code s t) (check : code.all (avoids "vcat") = Bool.true)
    (position : s.mem "vcat" 0 = Cell.mk .int 0) :
    t.mem "vcat" 0 = Cell.mk .int 0 :=
  (preserved M "vcat" 0 code check s t ran.ran).trans position

attribute [local irreducible] Kernels.original relabel AngleTable.evaluate AngleTrig.evaluate PositionGather.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (position : s.mem "vcat" 0 = Cell.mk .int 0)
    (input : MemoryAs s "vmul_8" 32 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) bounds (slice 109 35) s t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow sine)) := by
  let m := primitive rest
  let M := backend rest
  let a := (AngleTable.evaluate m 8192 "vmul_8" "vcat_1" s).val
  have ra : Trace M bounds (slice 109 5) s a :=
    pin ⟨(AngleTable.evaluate m 8192 "vmul_8" "vcat_1" s).property,
      AngleTable.safe m 8192 "vmul_8" "vcat_1" s bounds (by decide +kernel) (by decide +kernel)⟩
      AngleTable.reference_source
  have angles := AngleTable.first_row m 8192 "vmul_8" "vcat_1" s (by decide) input
  let b := (AngleTrig.evaluate m 8192 "vcat_1" "vcos" Bool.false a).val
  have rb : Trace M bounds (slice 114 5) a b :=
    pin ⟨(AngleTrig.evaluate m 8192 "vcat_1" "vcos" Bool.false a).property,
      AngleTrig.safe m 8192 "vcat_1" "vcos" Bool.false a bounds (by decide +kernel) (by decide +kernel)⟩
      (AngleTrig.reference_source Bool.false)
  have cosWords := AngleTrig.first_row rest 8192 "vcat_1" "vcos" Bool.false a (by decide) (fun _ => zero32) angles
  let c := (PositionGather.evaluate m 8192 "vcat" "vcos" "vindex" b).val
  have rc : Trace M bounds (slice 119 5) b c :=
    pin ⟨(PositionGather.evaluate m 8192 "vcat" "vcos" "vindex" b).property,
      PositionGather.safe m 8192 "vcat" "vcos" "vindex" b bounds
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ PositionGather.reference_cosine
  have cosGather := PositionGather.first_row m 8192 "vcat" "vcos" "vindex" b (by decide)
    (keep_position (ra.concat rb) (by decide +kernel) position) (fun _ => cosine) cosWords
  let d := (AngleTrig.evaluate m 8192 "vcat_1" "vsin" Bool.true c).val
  have rd : Trace M bounds (slice 124 5) c d :=
    pin ⟨(AngleTrig.evaluate m 8192 "vcat_1" "vsin" Bool.true c).property,
      AngleTrig.safe m 8192 "vcat_1" "vsin" Bool.true c bounds (by decide +kernel) (by decide +kernel)⟩
      (AngleTrig.reference_source Bool.true)
  have sinWords := AngleTrig.first_row rest 8192 "vcat_1" "vsin" Bool.true c (by decide) (fun _ => zero32)
    (keep (rb.concat rc) (by decide +kernel) angles)
  let names := PositionGather.nameMap
  let k := relabel names.symm d
  let sinRun := PositionGather.evaluate m 8192 "vcat" "vsin" "vindex_1" k
  let e := relabel names sinRun.val
  have h : sourceBounds names bounds = bounds := rfl
  have re : Trace M bounds (slice 129 5) d e :=
    PositionGather.reference_sine.transfer_trace M bounds d sinRun.val sinRun.property
      (h.symm ▸ PositionGather.safe m 8192 "vcat" "vsin" "vindex_1" k bounds
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have posD := keep_position (ra.concat (rb.concat (rc.concat rd))) (by decide +kernel) position
  have sinGather := PositionGather.first_row m 8192 "vcat" "vsin" "vindex_1" k (by decide)
    ((relabel_mem names.symm d "vcat" 0).trans posD) (fun _ => sine)
    (source_memory (names := names) rfl sinWords)
  obtain ⟨f, rf, cosCast⟩ := AngleCast.execute rest e "vindex" "vto_copy_14" (by decide +kernel) (by decide +kernel)
    (fun _ => cosine) (keep (rd.concat re) (by decide +kernel) cosGather) 27 _ AngleCast.reference_cosine
  obtain ⟨t, rg, sinCast⟩ := AngleCast.execute rest f "vindex_1" "vto_copy_15" (by decide +kernel) (by decide +kernel)
    (fun _ => sine) (keep rf (by decide +kernel) (target_memory (names := names) rfl sinGather))
    28 _ AngleCast.reference_sine
  exact ⟨t, pin (ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat rg)))))) layout,
    fun i hi => keep rg (by decide +kernel) cosCast i (hi.trans (by decide)),
    fun i hi => sinCast i (hi.trans (by decide))⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry
