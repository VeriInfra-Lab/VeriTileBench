import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.PositionReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTrig
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.PositionGather
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullTrigonometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_fwd
open FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 17000000

private abbrev body := local_mla_fa4_absorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev bounds := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds
private abbrev slice (offset width : Nat) := (body.drop offset).take width
private def gatheredWord (sine : Bool) (i : Nat) :=
  fp (AngleTrig.word sine (FiniteAngleTable.word i))

private def Gathered (s : State Word) (r : RegionName) (sine : Bool) : Prop :=
  ∀ i, i < 8192 → ∃ j : Fin 8192, s.mem r i = gatheredWord sine j

private theorem layout :
    slice 109 5 ++ (slice 114 5 ++ (slice 119 5 ++ (slice 124 5 ++ (slice 129 5 ++
      (slice 134 5 ++ slice 139 5))))) = slice 109 35 := rfl

private theorem gathered_frame {A : Algebra Word} {code : List ComputeStmt} {a b : State Word}
    {r : RegionName} {sine : Bool} (run : Trace A bounds code a b)
    (frame : code.all (avoids r) = Bool.true) (incoming : Gathered a r sine) :
    Gathered b r sine := by
  intro i live
  obtain ⟨j, known⟩ := incoming i live
  exact ⟨j, (preserved A r i code frame a b run.ran).trans known⟩

open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricPrecision (code names evaluate safe) in
attribute [local irreducible] evaluate relabel in
private theorem cast_observed (rest : Algebra Word) (s : State Word)
    (input output : RegionName) (sine : Bool)
    (read : 8192 ≤ bounds input) (write : 8192 ≤ bounds output)
    (data : Gathered s input sine) (register : Nat) (body : List ComputeStmt)
    (source : ProgramCorrespondence (names register) (code 8192 input output Bool.true).surfaceBody body) :
    ∃ t, Trace (backend rest) bounds body s t ∧ FiniteMemory t output 8192 := by
  let map := names register
  let m := primitive rest
  let a := relabel map.symm s
  let result := evaluate m 8192 input output Bool.true a
  have caps : sourceBounds map bounds = bounds := rfl
  have incoming : Gathered a input sine := by
    intro i live
    obtain ⟨j, word⟩ := data i live
    exact ⟨j, (relabel_mem map.symm s input i).trans word⟩
  have cast := FiniteAngleCast.narrowed rest a input output sine incoming
  refine ⟨relabel map result.val, source.transfer_trace (backend rest) bounds s result.val result.property
    (caps.symm ▸ safe m 8192 input output Bool.true a bounds read write), ?_⟩
  intro i live
  obtain ⟨value, word, finite⟩ := cast i live
  exact ⟨value, (relabel_mem map result.val output i).trans word, finite⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_fwd.Kernels.original
  relabel AngleTable.evaluate AngleTrig.evaluate PositionGather.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vmul_8" 4096 (fun i => fp (FiniteAngles.word i))) :
    ∃ t, Trace (backend rest) bounds (slice 109 35) s t ∧
      FiniteMemory t "vto_copy_14" 8192 ∧ FiniteMemory t "vto_copy_15" 8192 := by
  let m := primitive rest
  let M := backend rest
  let a := (AngleTable.evaluate m 8192 "vmul_8" "vcat_1" s).val
  have ra : Trace M bounds (slice 109 5) s a :=
    pin ⟨(AngleTable.evaluate m 8192 "vmul_8" "vcat_1" s).property,
      AngleTable.safe m 8192 "vmul_8" "vcat_1" s bounds (by decide +kernel) (by decide +kernel)⟩
      AngleTable.reference_source
  have angles := FiniteAngleTable.table rest s "vmul_8" "vcat_1" input
  let b := (AngleTrig.evaluate m 8192 "vcat_1" "vcos" Bool.false a).val
  have rb : Trace M bounds (slice 114 5) a b :=
    pin ⟨(AngleTrig.evaluate m 8192 "vcat_1" "vcos" Bool.false a).property,
      AngleTrig.safe m 8192 "vcat_1" "vcos" Bool.false a bounds (by decide +kernel) (by decide +kernel)⟩
      (AngleTrig.reference_source Bool.false)
  have cosWords := FiniteAngleTable.trig rest a "vcat_1" "vcos" Bool.false angles
  let c := (PositionGather.evaluate m 8192 "vcat" "vcos" "vindex" b).val
  have rc : Trace M bounds (slice 119 5) b c :=
    pin ⟨(PositionGather.evaluate m 8192 "vcat" "vcos" "vindex" b).property,
      PositionGather.safe m 8192 "vcat" "vcos" "vindex" b bounds
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ PositionGather.reference_cosine
  have cosGather : Gathered c "vindex" Bool.false :=
    PositionReadback.gather m 8192 "vcat" "vcos" "vindex" b
      (fun i => AngleTrig.word Bool.false (FiniteAngleTable.word i)) cosWords
  let d := (AngleTrig.evaluate m 8192 "vcat_1" "vsin" Bool.true c).val
  have rd : Trace M bounds (slice 124 5) c d :=
    pin ⟨(AngleTrig.evaluate m 8192 "vcat_1" "vsin" Bool.true c).property,
      AngleTrig.safe m 8192 "vcat_1" "vsin" Bool.true c bounds (by decide +kernel) (by decide +kernel)⟩
      (AngleTrig.reference_source Bool.true)
  have sinWords := FiniteAngleTable.trig rest c "vcat_1" "vsin" Bool.true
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
  have atSource : MemoryAs k "vsin" 8192
      (fun i => fp (AngleTrig.word Bool.true (FiniteAngleTable.word i))) :=
    source_memory (names := names) rfl sinWords
  have sinRaw := PositionReadback.gather m 8192 "vcat" "vsin" "vindex_1" k _ atSource
  have sinGather : Gathered e "vindex_1" Bool.true := by
    intro i live
    obtain ⟨j, word⟩ := sinRaw i live
    exact ⟨j, (relabel_mem names sinRun.val "vindex_1" i).trans word⟩
  obtain ⟨f, rf, cosReady⟩ := cast_observed rest e "vindex" "vto_copy_14" Bool.false
    (by decide +kernel) (by decide +kernel)
    (gathered_frame (rd.concat re) (by decide +kernel) cosGather) 27 _ AngleCast.reference_cosine
  obtain ⟨t, rg, sinReady⟩ := cast_observed rest f "vindex_1" "vto_copy_15" Bool.true
    (by decide +kernel) (by decide +kernel)
    (gathered_frame rf (by decide +kernel) sinGather) 28 _ AngleCast.reference_sine
  have stable : FiniteMemory t "vto_copy_14" 8192 := by
    intro i live
    obtain ⟨v, word, finite⟩ := cosReady i live
    exact ⟨v, (preserved M "vto_copy_14" i _ (by decide +kernel) f t rg.ran).trans word, finite⟩
  exact ⟨t, pin (ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat rg)))))) layout,
    stable, sinReady⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullTrigonometry
