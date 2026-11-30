import bench.bug_detection.tasks.ben_grouped_moe.Proofs.FP.PackSource
namespace VeriTile.Triton.FP.GroupedMoE
open VeriTile Triton FP.Structural
variable {α : Type} [Inhabited α]
open VeriTile.Bench.BugDetection.ben_grouped_moe
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

private def weightUpdate : ComputeExpr .real [] :=
  match packingSlot.drop 4 with
  | [.assign .real [] _ expr] => expr
  | _ => .opaque "unreachable weight update"

theorem packing_slot_update :
    packingSlot=packingSlot.take 4++[.assign .real [] "weight" weightUpdate] := rfl

theorem updated_weight_replaces_bf16 (M : Algebra α) (s t : State α)
    (h : run M packingSlot s=some t) : t.regs .bf16 [] "weight"=none := by
  rw [packing_slot_update,run_append] at h
  cases prior : run M (packingSlot.take 4) s with
  | none => simp [prior] at h
  | some before =>
    simp only [prior,bind,Option.bind,run,step] at h
    cases value : evalExpr M weightUpdate before with
    | none => simp [value] at h
    | some word =>
      simp only [value,Option.some.injEq] at h
      subst t
      simp [State.setReg]

theorem missing_bf16_weight (M : Algebra α) (slot : Nat) (s : State α)
    (missing : s.regs .bf16 [] "weight"=none) :
    run M packingSlot (s.setReg "slot" .nat [] (fun _=>slot))=none := by
  cases tok : s.regs .nat [] "token" <;> cases exp : s.regs .nat [] "expert" <;>
    cases active : s.regs .bool [] "active" <;>
    simp [packingSlot,packTokenCode,packing,candidateExpertBody,Kernels.candidate,ComputeKernel.surfaceBody,
      run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,missing,Option.bind,
      tok,exp,active,Region.cast,ComputeDType.eraseDType,numericEq]

theorem packing_slots_fail (M : Algebra α) (s : State α) :
    range M "slot" 0 6 1 packingSlot s=none := by
  rw [range.eq_1]
  norm_num only [Nat.one_ne_zero,if_false,show (0:Nat)<6 by decide,if_true,Nat.zero_add]
  cases first : run M packingSlot (s.setReg "slot" .nat [] (fun _=>0)) with
  | none => simp [first,Option.bind]
  | some t =>
    have missing := updated_weight_replaces_bf16 M _ t first
    have second := missing_bf16_weight M 1 t missing
    simp only [first,bind,Option.bind]
    rw [range.eq_1]
    norm_num [second,bind,Option.bind]

theorem pack_token_fails (M : Algebra α) (s : State α) : run M packTokenCode s=none := by
  rw [token_parts,List.append_assoc,run_append]
  cases init : run M tokenInit s with
  | none => rfl
  | some ready =>
    simp only [List.cons_append,List.nil_append,bind,Option.bind,run,step,evalOp_unfold,packing_slots_fail]

theorem packing_fails (M : Algebra α) (s : State α) : run M packing s=none := by
  have loop (t : State α) : range M "token" 0 16 1 packTokenCode t=none := by
    rw [range.eq_1]
    norm_num [pack_token_fails,bind,Option.bind]
  rw [pack_parts,run_append]
  cases init : run M packInit s with
  | none => rfl
  | some ready =>
    simp only [bind,Option.bind,run,step,evalOp_unfold,loop]

theorem candidate_returns_none (M : Algebra α) (s : State α) :
    run M Kernels.candidate.surfaceBody s=none := by
  have body (t : State α) : run M (packing++groupedBranches) t=none := by
    rw [run_append,packing_fails]
    rfl
  have experts (t : State α) : range M "expert" 0 128 1 (packing++groupedBranches) t=none := by
    rw [range.eq_1]
    norm_num [body,bind,Option.bind]
  rw [candidate_factors,List.append_assoc,run_append]
  cases started : run M groupedPrefix s with
  | none => rfl
  | some ready =>
    simp only [List.cons_append,List.nil_append,bind,Option.bind,run,step,evalOp_unfold,experts]

#axiomsClean packing_slot_update
#axiomsClean updated_weight_replaces_bf16
#axiomsClean missing_bf16_weight
#axiomsClean packing_slots_fail
#axiomsClean candidate_returns_none
end
end VeriTile.Triton.FP.GroupedMoE
