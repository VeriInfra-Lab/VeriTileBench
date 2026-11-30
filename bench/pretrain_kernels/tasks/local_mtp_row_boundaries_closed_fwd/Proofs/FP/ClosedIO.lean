import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedBinding
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedOriginalFrameIO
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedCandidateFrameIO
import VeriTile.Triton.Float.GuardedProgramIO

namespace VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.SourceProof
open VeriTile Triton FP.MTPBoundary
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Outside Frames)
open scoped VeriTile.Spec
open scoped BigOperators
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem input_count {α : Type} [Inhabited α] (v : (interface α).Inputs)
    (s : State α) (valid : IO.FP.admissible v) (binding : (interface α).InputBinding v s) :
    countFlags (inputFlags s)=2 := by
  have each (j : Lane) : (s.mem "input0" j.val).read .int=
      v (0 : Fin 1) (⟨j.val,j.isLt.trans (by decide)⟩,PUnit.unit) := by
    have h : (s.mem "input0" (TileShape.linearIndex [128] (⟨j.val,j.isLt.trans (by decide)⟩,PUnit.unit))).read .int=
        v (0 : Fin 1) (⟨j.val,j.isLt.trans (by decide)⟩,PUnit.unit) :=
      binding (0 : Fin 1) (⟨j.val,j.isLt.trans (by decide)⟩,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  calc
    countFlags (inputFlags s) =
        ∑ j : Lane, if (2 : Int)=v (0 : Fin 1) (⟨j.val,j.isLt.trans (by decide)⟩,PUnit.unit) then (1 : Nat) else 0 := by
      unfold countFlags
      apply Finset.sum_congr rfl
      intro j _
      simp only [inputFlags,each j,decide_eq_true_eq]
      exact if_congr eq_comm rfl rfl
    _ = 2 := valid.1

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

theorem equivalent {α : Type} [Inhabited α] (M : Algebra α) (exactCast : SmallFP64Cast M)
    (Allowed : (interface α).Inputs→Prop) (D : FP.Guarded.Domain α) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false Allowed D ≡[R] pipeline M Bool.true Allowed D := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro v admissible bounds bounded initial binding
  change (interface α).InBounds bounds v at bounded
  obtain ⟨bl,br,tailBounds⟩ := bounds_match v bounds bounded
  let launch := (invocation M Bool.false).initial initial
  have boundInputs : (interface α).InputBinding v launch := by
    intro port i active
    change (interface α).InputCells v initial at binding
    have bound : (interface α).InputBinding v initial := binding.toInputBinding
    have sameMem : launch.mem=initial.mem := Invocation.initial_mem _ _
    simpa only [sameMem] using bound port i active
  have count : countFlags (inputFlags launch)=2 := input_count v launch admissible.1 boundInputs
  obtain ⟨l,r,old,new,lf,rf,output⟩ :=
    closed_execution M exactCast bounds launch bl br tailBounds count
  have oldCode : Kernels.original.surfaceBody=originalClosedBody := original_closed_source
  have newCode : Kernels.candidate.surfaceBody=candidateClosedBody := candidate_closed_source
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
    change TileIndex [4] at i
    change mapCell id (l.mem "out" (TileShape.linearIndex [4] i)) =
      mapCell id (r.mem "out" (TileShape.linearIndex [4] i))
    rw [show TileShape.linearIndex [4] i=i.1.val by simp [TileShape.linearIndex,TileShape.product],output i.1]
  · intro region offset outside
    exact (lf region offset (original_outside v region offset outside)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)
  · intro region offset outside
    exact (rf region offset (candidate_outside v region offset outside)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)


#axiomsClean input_count
#axiomsClean equivalent

end
end VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.SourceProof
