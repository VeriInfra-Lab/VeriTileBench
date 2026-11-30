import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Flow
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.GatherSafety
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.SafeStages
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Interface

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem original_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (cap : Capacity bounds)
    (seed : State Carrier) (stages : OriginalTrace rest seed)
    (labels : Fin 256 → Int) (labelCells : ∀ i, seed.mem "parameter0" i.val=Cell.mk .int (labels i))
    (labelBounds : ∀ i, 0≤labels i ∧ labels i<1024) :
    Safety.traceSafeList (model rest) bounds
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.original.surfaceBody seed := by
  have valid : ∀ j : Fin 256, 0≤(stages.s9.mem "vwhere_1" j.val).read .int ∧
      (stages.s9.mem "vwhere_1" j.val).read .int<1024 := by
    intro j
    rw [original_gather_cells rest seed stages labels labelCells j]
    exact safeTarget_bounds _ _ (labelBounds j)
  rw [original_stages]
  simp only [List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_0 rest bounds cap.parameter1 cap.vge seed,?_⟩
  intro s0 ran0
  have eq0 : s0=stages.s0 := Option.some.inj (ran0.symm.trans stages.h0)
  subst s0
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_1 rest bounds cap.vge cap.parameter0 cap.vwhere stages.s0,?_⟩
  intro s1 ran1
  have eq1 : s1=stages.s1 := Option.some.inj (ran1.symm.trans stages.h1)
  subst s1
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_2 rest bounds cap.vge cap.vwhere cap.vwhere_1 stages.s1,?_⟩
  intro s2 ran2
  have eq2 : s2=stages.s2 := Option.some.inj (ran2.symm.trans stages.h2)
  subst s2
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_3 rest bounds cap.input0 cap.vto_copy stages.s2,?_⟩
  intro s3 ran3
  have eq3 : s3=stages.s3 := Option.some.inj (ran3.symm.trans stages.h3)
  subst s3
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_4 rest bounds cap.vto_copy cap.vmax_1_value stages.s3,?_⟩
  intro s4 ran4
  have eq4 : s4=stages.s4 := Option.some.inj (ran4.symm.trans stages.h4)
  subst s4
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_5 rest bounds cap.vto_copy cap.vmax_1_index stages.s4,?_⟩
  intro s5 ran5
  have eq5 : s5=stages.s5 := Option.some.inj (ran5.symm.trans stages.h5)
  subst s5
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_6 rest bounds cap.vto_copy cap.vmax_1_value cap.vsub stages.s5,?_⟩
  intro s6 ran6
  have eq6 : s6=stages.s6 := Option.some.inj (ran6.symm.trans stages.h6)
  subst s6
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_7 rest bounds cap.vsub cap.vexp stages.s6,?_⟩
  intro s7 ran7
  have eq7 : s7=stages.s7 := Option.some.inj (ran7.symm.trans stages.h7)
  subst s7
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_8 rest bounds cap.vexp cap.vsum_1 stages.s7,?_⟩
  intro s8 ran8
  have eq8 : s8=stages.s8 := Option.some.inj (ran8.symm.trans stages.h8)
  subst s8
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_9 rest bounds cap.vsum_1 cap.vlog stages.s8,?_⟩
  intro s9 ran9
  have eq9 : s9=stages.s9 := Option.some.inj (ran9.symm.trans stages.h9)
  subst s9
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_10 rest bounds cap.vto_copy cap.vwhere_1 cap.vgather stages.s9 valid,?_⟩
  intro s10 ran10
  have eq10 : s10=stages.s10 := Option.some.inj (ran10.symm.trans stages.h10)
  subst s10
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_11 rest bounds cap.vgather cap.vmax_1_value cap.vsub_1 stages.s10,?_⟩
  intro s11 ran11
  have eq11 : s11=stages.s11 := Option.some.inj (ran11.symm.trans stages.h11)
  subst s11
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_12 rest bounds cap.vsub_1 cap.vlog cap.vsub_2 stages.s11,?_⟩
  intro s12 ran12
  have eq12 : s12=stages.s12 := Option.some.inj (ran12.symm.trans stages.h12)
  subst s12
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_13 rest bounds cap.vsub_2 cap.vneg stages.s12,?_⟩
  intro s13 ran13
  have eq13 : s13=stages.s13 := Option.some.inj (ran13.symm.trans stages.h13)
  subst s13
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_14 rest bounds cap.vge cap.vneg cap.vwhere_2 stages.s13,?_⟩
  intro s14 ran14
  have eq14 : s14=stages.s14 := Option.some.inj (ran14.symm.trans stages.h14)
  subst s14
  exact safe_original_15 rest bounds cap.vwhere_2 cap.out stages.s14

theorem candidate_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (cap : Capacity bounds)
    (seed : State Carrier) (stages : CandidateTrace rest seed)
    (labels : Fin 256 → Int) (labelCells : ∀ i, seed.mem "parameter0" i.val=Cell.mk .int (labels i))
    (labelBounds : ∀ i, 0≤labels i ∧ labels i<1024) :
    Safety.traceSafeList (model rest) bounds
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.candidate.surfaceBody seed := by
  have valid : ∀ j : Fin 256, 0≤(stages.s9.mem "candidate_vclamp_min" j.val).read .int ∧
      (stages.s9.mem "candidate_vclamp_min" j.val).read .int<1024 := by
    intro j
    rw [candidate_gather_cells rest seed stages labels labelCells (fun j=>(labelBounds j).1) j]
    exact safeTarget_bounds _ _ (labelBounds j)
  rw [candidate_stages]
  simp only [List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_0 rest bounds cap.parameter1 cap.candidate_vge seed,?_⟩
  intro s0 ran0
  have eq0 : s0=stages.s0 := Option.some.inj (ran0.symm.trans stages.h0)
  subst s0
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_1 rest bounds cap.candidate_vge cap.parameter0 cap.candidate_vwhere stages.s0,?_⟩
  intro s1 ran1
  have eq1 : s1=stages.s1 := Option.some.inj (ran1.symm.trans stages.h1)
  subst s1
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_2 rest bounds cap.input0 cap.candidate_vto_copy stages.s1,?_⟩
  intro s2 ran2
  have eq2 : s2=stages.s2 := Option.some.inj (ran2.symm.trans stages.h2)
  subst s2
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_3 rest bounds cap.candidate_vwhere cap.candidate_vne stages.s2,?_⟩
  intro s3 ran3
  have eq3 : s3=stages.s3 := Option.some.inj (ran3.symm.trans stages.h3)
  subst s3
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_4 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_value stages.s3,?_⟩
  intro s4 ran4
  have eq4 : s4=stages.s4 := Option.some.inj (ran4.symm.trans stages.h4)
  subst s4
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_5 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_index stages.s4,?_⟩
  intro s5 ran5
  have eq5 : s5=stages.s5 := Option.some.inj (ran5.symm.trans stages.h5)
  subst s5
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_6 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_value cap.candidate_vsub stages.s5,?_⟩
  intro s6 ran6
  have eq6 : s6=stages.s6 := Option.some.inj (ran6.symm.trans stages.h6)
  subst s6
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_7 rest bounds cap.candidate_vsub cap.candidate_vexp stages.s6,?_⟩
  intro s7 ran7
  have eq7 : s7=stages.s7 := Option.some.inj (ran7.symm.trans stages.h7)
  subst s7
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_8 rest bounds cap.candidate_vexp cap.candidate_vsum_1 stages.s7,?_⟩
  intro s8 ran8
  have eq8 : s8=stages.s8 := Option.some.inj (ran8.symm.trans stages.h8)
  subst s8
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_9 rest bounds cap.candidate_vwhere cap.candidate_vclamp_min stages.s8,?_⟩
  intro s9 ran9
  have eq9 : s9=stages.s9 := Option.some.inj (ran9.symm.trans stages.h9)
  subst s9
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_10 rest bounds cap.candidate_vto_copy cap.candidate_vclamp_min cap.candidate_vgather stages.s9 valid,?_⟩
  intro s10 ran10
  have eq10 : s10=stages.s10 := Option.some.inj (ran10.symm.trans stages.h10)
  subst s10
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_11 rest bounds cap.candidate_vgather cap.candidate_vmax_1_value cap.candidate_vsub_1 stages.s10,?_⟩
  intro s11 ran11
  have eq11 : s11=stages.s11 := Option.some.inj (ran11.symm.trans stages.h11)
  subst s11
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_12 rest bounds cap.candidate_vsum_1 cap.candidate_vlog stages.s11,?_⟩
  intro s12 ran12
  have eq12 : s12=stages.s12 := Option.some.inj (ran12.symm.trans stages.h12)
  subst s12
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_13 rest bounds cap.candidate_vsub_1 cap.candidate_vlog cap.candidate_vsub_2 stages.s12,?_⟩
  intro s13 ran13
  have eq13 : s13=stages.s13 := Option.some.inj (ran13.symm.trans stages.h13)
  subst s13
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_14 rest bounds cap.candidate_vsub_2 cap.candidate_vneg stages.s13,?_⟩
  intro s14 ran14
  have eq14 : s14=stages.s14 := Option.some.inj (ran14.symm.trans stages.h14)
  subst s14
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_15 rest bounds cap.candidate_vne cap.candidate_vneg cap.candidate_vwhere_2 stages.s14,?_⟩
  intro s15 ran15
  have eq15 : s15=stages.s15 := Option.some.inj (ran15.symm.trans stages.h15)
  subst s15
  exact safe_candidate_16 rest bounds cap.candidate_vwhere_2 cap.out stages.s15

def source (candidate : Bool) :=
  if candidate then VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.candidate else VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.original

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (interface Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun vals=>admissible vals ∧ allowed vals) domain where
  jobs := [{kernel:=source candidate,backend:=model rest,pids:=fun _=>0}]
  outputPrecision := [.fp32]

theorem same_observation (rest : Algebra Carrier) (allowed : (interface Carrier).Inputs → Prop)
    (domain : FP.Guarded.Domain Carrier) (vals : (interface Carrier).Inputs)
    (left right : State Carrier)
    (cells : ∀ j : Fin 256, left.mem "out" j.val=right.mem "out" j.val) :
    (pipeline rest Bool.false allowed domain).implementation.toProgramIO.OutputsEqual
      ((pipeline rest Bool.false allowed domain).implementation.relativeVariant
        (pipeline rest Bool.true allowed domain).implementation) vals left right := by
  intro o j _
  have ho : o = (0 : Fin 1) := Fin.eq_zero o
  subst o
  change mapCell id (left.mem "out" (TileShape.linearIndex [256] j)) =
    mapCell id (right.mem "out" (TileShape.linearIndex [256] j))
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    congrArg (mapCell id) (cells j.1)

theorem equivalent (rest : Algebra Carrier) (allowed : (interface Carrier).Inputs → Prop)
    (domain : FP.Guarded.Domain Carrier) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals allowedInput bounds bounded initial input
  let job : Invocation Carrier := {kernel:=source Bool.false,backend:=model rest,pids:=fun _=>0}
  let seed := job.initial initial
  let original := originalTrace rest seed
  let revisited := candidateTrace rest seed
  change (interface Carrier).Inputs at vals
  let labels : Fin 256 → Int := fun j => vals (0 : Fin 3) (j,PUnit.unit)
  have labelCells (j : Fin 256) : seed.mem "parameter0" j.val=Cell.mk .int (labels j) := by
    change (job.initial initial).mem "parameter0" j.val=_
    rw [Invocation.initial_mem]
    exact typed_label vals initial input j
  have labelBounds (j : Fin 256) : 0≤labels j ∧ labels j<1024 := allowedInput.1 j
  have capacity := capacities bounds vals bounded
  refine ⟨?_,?_,original.s15,revisited.s16,?_,?_,?_,?_,?_⟩
  · simp [pipeline,source,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,
      scheduleSafe_singleton,Invocation.Safe,TraceSafe]
    exact original_safe rest bounds capacity seed original labels labelCells labelBounds
  · simp [pipeline,source,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,
      scheduleSafe_singleton,Invocation.Safe,TraceSafe]
    exact candidate_safe rest bounds capacity seed revisited labels labelCells labelBounds
  · simpa [pipeline,source,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,
      runSchedule_singleton,Invocation.run,FP.Structural.exec] using original_run rest seed original
  · simpa [pipeline,source,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,
      runSchedule_singleton,Invocation.run,FP.Structural.exec] using candidate_run rest seed revisited
  · exact same_observation rest allowed domain vals original.s15 revisited.s16
      (trace_equal rest seed original revisited labels labelCells labelBounds)
  · intro region off outside
    have exterior := outside_all vals region off outside
    exact (original_frame rest seed original region off
      exterior.vge exterior.vwhere exterior.vwhere_1 exterior.vto_copy exterior.vmax_1_value exterior.vmax_1_index exterior.vsub exterior.vexp exterior.vsum_1 exterior.vlog exterior.vgather exterior.vsub_1 exterior.vsub_2 exterior.vneg exterior.vwhere_2 exterior.out).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) region) off)
  · intro region off outside
    have exterior := outside_all vals region off outside
    exact (candidate_frame rest seed revisited region off
      exterior.candidate_vge exterior.candidate_vwhere exterior.candidate_vto_copy exterior.candidate_vne exterior.candidate_vmax_1_value exterior.candidate_vmax_1_index exterior.candidate_vsub exterior.candidate_vexp exterior.candidate_vsum_1 exterior.candidate_vclamp_min exterior.candidate_vgather exterior.candidate_vsub_1 exterior.candidate_vlog exterior.candidate_vsub_2 exterior.candidate_vneg exterior.candidate_vwhere_2 exterior.out).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) region) off)

#axiomsClean original_safe
#axiomsClean candidate_safe
#axiomsClean equivalent
#print_fp_assumptions equivalent
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
