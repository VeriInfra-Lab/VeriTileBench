import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedWhole
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedBinding
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedOriginalInterface
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedCandidateInterface
import VeriTile.Triton.Float.GuardedProgramIO

namespace VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
open VeriTile Triton FP.Structural FP.RouterScratch
open VeriTile.Triton.FP.StableTopKScratch (Trace Window Outside Frames)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then Kernels.candidate else Kernels.original

def invocation {α : Type} (M : Algebra α) (candidate : Bool) : Invocation α where
  kernel := source candidate
  backend := M
  pids := fun _=>0

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (Allowed : (interface α).Inputs→Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (interface α) (fun v=>IO.FP.admissible v ∧ Allowed v) D where
  jobs := [invocation M candidate]
  outputPrecision := [.fp32]

theorem equivalent {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (Allowed : (interface α).Inputs→Prop) (D : FP.Guarded.Domain α) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline (model rest eq lt) Bool.false Allowed D ≡[R] pipeline (model rest eq lt) Bool.true Allowed D := by
  let M := model rest eq lt
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro v _ bounds bounded initial _
  change (interface α).InBounds bounds v at bounded
  have bl := original_bounds v bounds bounded
  have br := candidate_bounds v bounds bounded
  let launch := (invocation M Bool.false).initial initial
  obtain ⟨l,r,old,new,lf,rf,output⟩ := biased_route rest eq lt bounds launch launch bl br (fun _=>rfl)
  have oldCode : Kernels.original.surfaceBody=biasedBody (biasedScratch Bool.false) := biased_original
  have newCode : Kernels.candidate.surfaceBody=biasedBody (biasedScratch Bool.true) := biased_candidate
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
    change TileIndex [32768] at i
    change mapCell id (l.mem "out" (TileShape.linearIndex [32768] i)) =
      mapCell id (r.mem "out" (TileShape.linearIndex [32768] i))
    rw [show TileShape.linearIndex [32768] i=i.1.val by simp [TileShape.linearIndex,TileShape.product],output i.1]
  · intro region offset outside
    exact (lf region offset (original_outside v region offset outside)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)
  · intro region offset outside
    exact (rf region offset (candidate_outside v region offset outside)).trans
      (congrFun (congrFun (Invocation.initial_mem _ _) region) offset)

#axiomsClean equivalent

end
end VeriTile.Bench.PretrainKernels.local_route_expert_bias.SourceProof
