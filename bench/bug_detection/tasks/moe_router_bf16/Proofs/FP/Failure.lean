import bench.bug_detection.tasks.moe_router_bf16.Proofs.FP.Source

namespace VeriTile.Triton.FP.MoERouterBF16
open VeriTile Triton FP.Structural
variable {α : Type} [Inhabited α]
open VeriTile.Triton.FP.MoETopKRenorm (emptyLoop setupCode)
open VeriTile.Bench.BugDetection.moe_router_bf16
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6200000

def remExpr : ComputeExpr .real [16,128] :=
  match routeCode.drop 4 with
  | [.assign .real [16,128] _ expr] => expr
  | _ => .opaque "unreachable route fallback"

theorem last_route_assignment :
    ∃ expr : ComputeExpr .real [16,128],
      routeCode.drop 4=[.assign .real [16,128] "remaining" expr] :=
  ⟨remExpr,rfl⟩

theorem success_replaces_bf16 (M : Algebra α) (s t : State α)
    (h : run M routeCode s=some t) : t.regs .bf16 [16,128] "remaining"=none := by
  obtain ⟨expr,last⟩ := last_route_assignment
  have split : routeCode=routeCode.take 4++[.assign .real [16,128] "remaining" expr] :=
    (List.take_append_drop 4 routeCode).symm.trans (congrArg (routeCode.take 4 ++ ·) last)
  rw [split,run_append] at h
  cases prev : run M (routeCode.take 4) s with
  | none => simp [prev] at h
  | some rest =>
    simp only [prev,bind,Option.bind,run,step] at h
    cases value : evalExpr M expr rest with
    | none => simp [value] at h
    | some vals =>
      simp only [value,Option.some.injEq] at h
      subst t
      simp [State.setReg]

theorem no_bf16_route (M : Algebra α) (slot : Nat) (s : State α)
    (missing : s.regs .bf16 [16,128] "remaining"=none) :
    run M routeCode (s.setReg "slot" .nat [] (fun _=>slot))=none := by
  simp [routeCode,routeStmt,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,missing,Option.bind]

theorem routing_returns_none (M : Algebra α) (s : State α) : run M [routeStmt] s=none := by
  have rangeFailure : range M "slot" 0 6 1 routeCode s=none := by
    rw [range.eq_1]
    norm_num only [Nat.one_ne_zero,if_false,show (0:Nat)<6 by decide,if_true,Nat.zero_add]
    cases first : run M routeCode (s.setReg "slot" .nat [] (fun _=>0)) with
    | none => simp [first,Option.bind]
    | some t =>
      have missing := success_replaces_bf16 M _ t first
      have second := no_bf16_route M 1 t missing
      simp only [first,bind,Option.bind]
      rw [range.eq_1]
      norm_num [second,bind,Option.bind]
  rw [route_stmt]
  simp only [run,step,evalOp_unfold,bind,Option.bind,rangeFailure]

theorem candidate_returns_none (M : Algebra α) (s : State α) :
    run M Kernels.candidate.surfaceBody s=none := by
  change run M candidateCode s=none
  rw [candidate_code,run_append]
  cases run M setupCode s with
  | none => rfl
  | some first =>
    simp only [bind,Option.bind]
    rw [run_append]
    cases run M scoringCode first with
    | none => rfl
    | some second =>
      simp only [bind,Option.bind]
      rw [run_append,routing_returns_none]
      rfl

#axiomsClean candidate_returns_none
end
end VeriTile.Triton.FP.MoERouterBF16
