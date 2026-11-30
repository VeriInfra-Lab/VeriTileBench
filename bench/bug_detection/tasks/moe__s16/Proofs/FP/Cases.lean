import bench.bug_detection.tasks.moe__s16.Proofs.FP.PackLoop
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000

theorem guard_eval (M : Algebra Carrier) (count branch : Nat) (s : State Carrier)
    (current : s.regs .nat [] "count"=some (fun _=>count)) :
    FP.Structural.evalOp M none (countGuard branch) s=some (fun _=>decide (count=branch)) := by
  simp [countGuard,countGuardKernel,ComputeKernel.surfaceBody,evalOp_unfold,Option.bind,
    numericEq,current]
  rfl

theorem guard_safe (M : Algebra Carrier) (branch : Nat) (b : RegionName→Nat) (s : State Carrier) :
    Safety.safeOp M none b s (countGuard branch) := by
  simp [countGuard,countGuardKernel,ComputeKernel.surfaceBody,Safety.safeOp.eq_def]

private theorem skip_branch (M : Algebra Carrier) (b : RegionName→Nat) (count width : Nat)
    (code : List ComputeStmt) (s : State Carrier)
    (current : s.regs .nat [] "count"=some (fun _=>count)) (different : count≠width) :
    Trace M b [.ifThen (countGuard width) code] s s := by
  have known := guard_eval M count width s current
  simp only [decide_eq_false different] at known
  constructor
  · simp [run,step,known,Option.bind]
  · simp [Safety.traceSafeList,Safety.stepSafe,guard_safe,known,step,Option.bind]

private theorem take_branch (M : Algebra Carrier) (b : RegionName→Nat) (width : Nat)
    (code : List ComputeStmt) (s t : State Carrier)
    (current : s.regs .nat [] "count"=some (fun _=>width)) (executed : Trace M b code s t) :
    Trace M b [.ifThen (countGuard width) code] s t := by
  have known := guard_eval M width width s current
  simp only [decide_eq_true rfl] at known
  constructor
  · simp [run,step,known,Option.bind,executed.ran]
  · rw [Safety.traceSafeList_cons]
    refine ⟨?_,?_⟩
    · simpa [Safety.stepSafe,guard_safe,known] using executed.safe
    · intro _ _
      simp

private theorem skip_mapped (M : Algebra Carrier) (b : RegionName→Nat) (packed : Bool)
    (tokens count : Nat) (entries : List Nat) (s : State Carrier)
    (current : s.regs .nat [] "count"=some (fun _=>count))
    (different : ∀ i∈entries, count≠i+2) :
    Trace M b (entries.map (fun i => .ifThen (countGuard (i+2)) (projectionCode packed tokens (i+2)))) s s := by
  induction entries with
  | nil =>
    constructor <;> simp [run,Safety.traceSafeList]
  | cons first rest ih =>
    have one := skip_branch M b count (first+2) (projectionCode packed tokens (first+2)) s current
      (different first (by simp))
    have tail := ih (fun i present=>different i (by simp [present]))
    exact one.concat tail

theorem no_selected_branch (M : Algebra Carrier) (b : RegionName→Nat) (packed : Bool)
    (tokens : Nat) (s : State Carrier) (current : s.regs .nat [] "count"=some (fun _=>0)) :
    Trace M b (projections packed tokens) s s := by
  have first := skip_branch M b 0 1 (firstProjection packed tokens) s current (by decide)
  have tail := skip_mapped M b packed tokens 0 (List.range (tokens-1)) s current (fun i _=>by omega)
  exact first.concat tail

theorem full_selected_branch (M : Algebra Carrier) (b : RegionName→Nat) (packed : Bool)
    (tokens : Nat) (many : 1<tokens) (s t : State Carrier)
    (current : s.regs .nat [] "count"=some (fun _=>tokens))
    (executed : Trace M b (projectionCode packed tokens tokens) s t) :
    Trace M b (projections packed tokens) s t := by
  have first := skip_branch M b tokens 1 (firstProjection packed tokens) s current (by omega)
  have tail := skip_mapped M b packed tokens tokens (List.range (tokens-2)) s current (fun i inside=>by
    have h := List.mem_range.mp inside
    omega)
  have last := take_branch M b tokens (projectionCode packed tokens tokens) s t current executed
  have len : tokens-1=(tokens-2)+1 := by omega
  have width : tokens-2+2=tokens := by omega
  simpa only [projections,len,List.range_succ,List.map_append,List.map_cons,List.map_nil,width,
    List.singleton_append,List.cons_append] using first.concat (tail.concat last)

#axiomsClean full_selected_branch
#axiomsClean no_selected_branch
end
end VeriTile.Triton.FP.MoEPacked
