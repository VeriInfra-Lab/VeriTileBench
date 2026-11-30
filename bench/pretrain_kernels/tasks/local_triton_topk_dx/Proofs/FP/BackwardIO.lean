import bench.pretrain_kernels.tasks.local_triton_topk_dx.Proofs.FP.BackwardBindings
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PairExecution
import bench.pretrain_kernels.tasks.local_triton_topk_dx.IO
import VeriTile.Triton.Float.GuardedProgramIO

namespace VeriTile.Bench.PretrainKernels.local_triton_topk_dx.SourceProof
open VeriTile Triton FP.Structural FP.StableTopKScratch
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := IO.FP.io α

private theorem complete_bound {n b : Nat} (positive : 0<n) (lanes : ∀ i : Fin n, i.val<b) : n≤b := by
  have p : n-1 < b := lanes ⟨n-1,by omega⟩
  omega

private theorem outside_interval {n : Nat} (r write : RegionName) (offset : Nat)
    (skip : ∀ k : Fin n, offset=k.val → Or (r ≠ write) (offset ≠ k.val)) :
    Or (r ≠ write) (n ≤ offset) := by
  by_cases h : offset<n
  · have out := skip ⟨offset,h⟩ rfl
    exact Or.inl (out.resolve_right (fun e=>e rfl))
  · exact Or.inr (by omega)

theorem bounds_match {α : Type} (v : (interface α).Inputs) (b : RegionName→Nat)
    (valid : (interface α).InBounds b v) :
    BackwardBounds leftScratch b ∧ BackwardBounds rightScratch b := by
  have bound_input0 : 1048576≤b "input0" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "input0" :=
      valid.2.1 (0 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_input1 : 2048≤b "input1" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [2048] (j,PUnit.unit)<b "input1" :=
      valid.2.1 (1 : Fin 2) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_out : 1048576≤b "out" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "out" :=
      valid.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_literal_nan : 1≤b "literal_nan" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "literal_nan" :=
      valid.2.2.2 (0 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_visnan : 1048576≤b "visnan" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "visnan" :=
      valid.2.2.2 (1 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_vwhere : 1048576≤b "vwhere" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "vwhere" :=
      valid.2.2.2 (2 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_vsort_value : 1048576≤b "vsort_value" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "vsort_value" :=
      valid.2.2.2 (3 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_vsort_index : 1048576≤b "vsort_index" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "vsort_index" :=
      valid.2.2.2 (4 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_vscatter_add : 1048576≤b "vscatter_add" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "vscatter_add" :=
      valid.2.2.2 (5 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_literal_nan : 1≤b "candidate_literal_nan" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1] (j,PUnit.unit)<b "candidate_literal_nan" :=
      valid.2.2.2 (6 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_visnan : 1048576≤b "candidate_visnan" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "candidate_visnan" :=
      valid.2.2.2 (7 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_vwhere : 1048576≤b "candidate_vwhere" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "candidate_vwhere" :=
      valid.2.2.2 (8 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_vsort_value : 1048576≤b "candidate_vsort_value" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "candidate_vsort_value" :=
      valid.2.2.2 (9 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_vsort_index : 1048576≤b "candidate_vsort_index" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "candidate_vsort_index" :=
      valid.2.2.2 (10 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  have bound_candidate_vscatter_add : 1048576≤b "candidate_vscatter_add" := complete_bound (by decide) fun j=>by
    have lane : TileShape.linearIndex [1048576] (j,PUnit.unit)<b "candidate_vscatter_add" :=
      valid.2.2.2 (11 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using lane
  exact ⟨⟨⟨bound_input0,bound_literal_nan,bound_visnan,bound_vwhere,bound_vsort_value,bound_vsort_index⟩,bound_input1,bound_vscatter_add,bound_out⟩,⟨⟨bound_input0,bound_candidate_literal_nan,bound_candidate_visnan,bound_candidate_vwhere,bound_candidate_vsort_value,bound_candidate_vsort_index⟩,bound_input1,bound_candidate_vscatter_add,bound_out⟩⟩

theorem outside_cover {α : Type} (v : (interface α).Inputs) (r : RegionName) (offset : Nat)
    (outside : (interface α).Outside v r offset) (chooseCandidate : Bool) :
    Outside (backwardWrites (scratchBindings chooseCandidate)) r offset := by
  have frame_out : Or (r ≠ "out") (1048576 ≤ offset) := outside_interval r "out" offset (fun j _=>by
    have x : Or (r ≠ "out") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_literal_nan : Or (r ≠ "literal_nan") (1 ≤ offset) := outside_interval r "literal_nan" offset (fun j _=>by
    have x : Or (r ≠ "literal_nan") (offset ≠ TileShape.linearIndex [1] (j,PUnit.unit)) :=
      outside.2 (0 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_visnan : Or (r ≠ "visnan") (1048576 ≤ offset) := outside_interval r "visnan" offset (fun j _=>by
    have x : Or (r ≠ "visnan") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (1 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_vwhere : Or (r ≠ "vwhere") (1048576 ≤ offset) := outside_interval r "vwhere" offset (fun j _=>by
    have x : Or (r ≠ "vwhere") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (2 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_vsort_value : Or (r ≠ "vsort_value") (1048576 ≤ offset) := outside_interval r "vsort_value" offset (fun j _=>by
    have x : Or (r ≠ "vsort_value") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (3 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_vsort_index : Or (r ≠ "vsort_index") (1048576 ≤ offset) := outside_interval r "vsort_index" offset (fun j _=>by
    have x : Or (r ≠ "vsort_index") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (4 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_vscatter_add : Or (r ≠ "vscatter_add") (1048576 ≤ offset) := outside_interval r "vscatter_add" offset (fun j _=>by
    have x : Or (r ≠ "vscatter_add") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (5 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_literal_nan : Or (r ≠ "candidate_literal_nan") (1 ≤ offset) := outside_interval r "candidate_literal_nan" offset (fun j _=>by
    have x : Or (r ≠ "candidate_literal_nan") (offset ≠ TileShape.linearIndex [1] (j,PUnit.unit)) :=
      outside.2 (6 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_visnan : Or (r ≠ "candidate_visnan") (1048576 ≤ offset) := outside_interval r "candidate_visnan" offset (fun j _=>by
    have x : Or (r ≠ "candidate_visnan") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (7 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_vwhere : Or (r ≠ "candidate_vwhere") (1048576 ≤ offset) := outside_interval r "candidate_vwhere" offset (fun j _=>by
    have x : Or (r ≠ "candidate_vwhere") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (8 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_vsort_value : Or (r ≠ "candidate_vsort_value") (1048576 ≤ offset) := outside_interval r "candidate_vsort_value" offset (fun j _=>by
    have x : Or (r ≠ "candidate_vsort_value") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (9 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_vsort_index : Or (r ≠ "candidate_vsort_index") (1048576 ≤ offset) := outside_interval r "candidate_vsort_index" offset (fun j _=>by
    have x : Or (r ≠ "candidate_vsort_index") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (10 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  have frame_candidate_vscatter_add : Or (r ≠ "candidate_vscatter_add") (1048576 ≤ offset) := outside_interval r "candidate_vscatter_add" offset (fun j _=>by
    have x : Or (r ≠ "candidate_vscatter_add") (offset ≠ TileShape.linearIndex [1048576] (j,PUnit.unit)) :=
      outside.2 (11 : Fin 12) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using x)
  cases chooseCandidate
  · intro w listed
    change w ∈ ([("literal_nan",1), ("visnan",1048576), ("vwhere",1048576), ("vsort_value",1048576), ("vsort_index",1048576), ("vscatter_add",1048576), ("out",1048576)] : List Window) at listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · subst w; exact frame_literal_nan
    · subst w; exact frame_visnan
    · subst w; exact frame_vwhere
    · subst w; exact frame_vsort_value
    · subst w; exact frame_vsort_index
    · subst w; exact frame_vscatter_add
    · subst w; exact frame_out
  · intro w listed
    change w ∈ ([("candidate_literal_nan",1), ("candidate_visnan",1048576), ("candidate_vwhere",1048576), ("candidate_vsort_value",1048576), ("candidate_vsort_index",1048576), ("candidate_vscatter_add",1048576), ("out",1048576)] : List Window) at listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · subst w; exact frame_candidate_literal_nan
    · subst w; exact frame_candidate_visnan
    · subst w; exact frame_candidate_vwhere
    · subst w; exact frame_candidate_vsort_value
    · subst w; exact frame_candidate_vsort_index
    · subst w; exact frame_candidate_vscatter_add
    · subst w; exact frame_out

def source (candidate : Bool) : ComputeKernel := if candidate then Kernels.candidate else Kernels.original

def invocation {α : Type} (M : Algebra α) (candidate : Bool) : Invocation α where
  kernel := source candidate
  backend := M
  pids := fun _=>0

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (Allowed : (interface α).Inputs→Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (interface α) (fun v=>IO.FP.admissible v ∧ Allowed v) D where
  jobs := [invocation M candidate]
  outputPrecision := [.bf16]

theorem equivalent {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (Allowed : (interface α).Inputs→Prop) (D : FP.Guarded.Domain α) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline (model rest eq lt) Bool.false Allowed D ≡[R] pipeline (model rest eq lt) Bool.true Allowed D := by
  let M := model rest eq lt
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro v _ bounds bounded initial _
  change (interface α).InBounds bounds v at bounded
  obtain ⟨bl,br⟩ := bounds_match v bounds bounded
  let launch := (invocation M Bool.false).initial initial
  obtain ⟨l,r,old,new,lf,rf,output⟩ := backward_execution rest eq lt bounds bl br launch
  have oldCode : Kernels.original.surfaceBody=backwardBody leftScratch := backward_original
  have newCode : Kernels.candidate.surfaceBody=backwardBody rightScratch := backward_candidate
  have oldRun : runSchedule [invocation M Bool.false] initial=some l := by
    rw [runSchedule_singleton]
    change run M Kernels.original.surfaceBody launch=some l
    rw [oldCode]
    exact old.ran
  have newRun : runSchedule [invocation M Bool.true] initial=some r := by
    rw [runSchedule_singleton]
    change run M Kernels.candidate.surfaceBody launch=some r
    rw [newCode]
    exact new.ran
  have oldSafe : ScheduleSafe bounds [invocation M Bool.false] initial := by
    rw [scheduleSafe_singleton]
    change Safety.traceSafeList M bounds Kernels.original.surfaceBody launch
    rw [oldCode]
    exact old.safe
  have newSafe : ScheduleSafe bounds [invocation M Bool.true] initial := by
    rw [scheduleSafe_singleton]
    change Safety.traceSafeList M bounds Kernels.candidate.surfaceBody launch
    rw [newCode]
    exact new.safe
  refine ⟨oldSafe,newSafe,l,r,oldRun,newRun,?_,?_,?_⟩
  · intro slot i _
    change Fin 1 at slot
    have first : slot=(0 : Fin 1) := Fin.eq_zero slot
    subst slot
    change TileIndex [1048576] at i
    change mapCell id (l.mem "out" (TileShape.linearIndex [1048576] i)) =
      mapCell id (r.mem "out" (TileShape.linearIndex [1048576] i))
    rw [show TileShape.linearIndex [1048576] i=i.1.val by simp [TileShape.linearIndex,TileShape.product],output i.1]
  · intro region offset outside
    exact (lf region offset (outside_cover v region offset outside Bool.false)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)
  · intro region offset outside
    exact (rf region offset (outside_cover v region offset outside Bool.true)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)

#axiomsClean bounds_match
#axiomsClean outside_cover
#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_triton_topk_dx.SourceProof
