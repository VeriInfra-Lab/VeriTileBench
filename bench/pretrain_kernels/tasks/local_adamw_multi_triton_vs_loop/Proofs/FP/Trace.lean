import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.IO

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

abbrev interface := IO.FP.io Word

def bounds (r : RegionName) : Nat := if r ∈ interface.buffers then 16384 else 0

theorem declared_bound (i : Fin interface.buffers.length) (r : RegionName)
    (name : interface.buffers.get i=r) : bounds r=16384 := by
  subst r
  exact if_pos (List.get_mem _ _)

structure Execution (M : Algebra Word) (code : List ComputeStmt) (writes : List RegionName)
    (start : State Word) where
  finish : State Word
  done : run M code start=some finish
  safe : Safety.traceSafeList M bounds code start
  frame : ∀ r offset, r ∉ writes → finish.mem r offset=start.mem r offset

def Execution.nil (M : Algebra Word) (s : State Word) : Execution M [] [] s where
  finish := s
  done := by simp [run]
  safe := by simp
  frame := fun _ _ _=>rfl

def Execution.append {M : Algebra Word} {left right : List ComputeStmt} {a b : List RegionName}
    {s : State Word} (first : Execution M left a s)
    (second : Execution M right b first.finish) : Execution M (left++right) (a++b) s where
  finish := second.finish
  done := by rw [run_append,first.done]; exact second.done
  safe := by
    rw [Safety.traceSafeList_append]
    refine ⟨first.safe,?_⟩
    intro intermediate completed
    have same : intermediate=first.finish := Option.some.inj (completed.symm.trans first.done)
    subst intermediate
    exact second.safe
  frame := by
    intro r offset outside
    rw [List.mem_append,not_or] at outside
    exact (second.frame r offset outside.2).trans (first.frame r offset outside.1)

/-- A complete source block with one execution certificate for each entry state. -/
structure Plan (M : Algebra Word) where
  body : List ComputeStmt
  writes : List RegionName
  execute : ∀ s, Execution M body writes s

def Plan.join {M : Algebra Word} : List (Plan M) → Plan M
  | [] => ⟨[],[],Execution.nil M⟩
  | first :: tail =>
    let rest := join tail
    ⟨first.body ++ rest.body,first.writes ++ rest.writes,
      fun s => let lead := first.execute s
               lead.append (rest.execute lead.finish)⟩

theorem Plan.join_finish_nil (M : Algebra Word) (s : State Word) :
    ((Plan.join (M:=M) []).execute s).finish=s := rfl

theorem Plan.join_finish_cons {M : Algebra Word} (p : Plan M) (ps : List (Plan M)) (s : State Word) :
    ((Plan.join (p::ps)).execute s).finish=
      ((Plan.join ps).execute (p.execute s).finish).finish := rfl

#axiomsClean Execution.append
#axiomsClean Plan.join
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
