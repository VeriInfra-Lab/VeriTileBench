import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedDProbsPair
open VeriTile Triton FP.Structural
variable {α : Type} [Inhabited α]
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def scatterWidth (count : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vsort_index_ptr : RegionName := "vsort_index"
  let vindex_put_ptr : RegionName := "vindex_put"
  triton {
    r6_z = tl.arange($(count))
    r6_value = tl.cast(0.0, tl.bfloat16)
    for r6_lane in range($(1536)) {
      r6_value = tl.where(tl.load($(vsort_index_ptr) + (r6_lane % $(32768)), dtype=tl.int64) == r6_z, r6_value + tl.load($(vto_copy_3_ptr) + (r6_lane % $(1536)), dtype=tl.bfloat16), r6_value)
    }
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(count)])
    tl.store($(vindex_put_ptr) + r6_z, r6_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r6_lane" (.constNat 0) (.constNat 1536)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl


def init (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (scatterStartBlock n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,Option.bind,ofFloat,toFloat]
  rfl

theorem init_scalar (n : Nat) (M : Algebra α) (s : State α) :
    ∃ v, (init n M s).val.regs .bf16 [] "r6_value"=some v := by
  simp [init,State.setReg]

theorem init_line (n : Nat) (M : Algebra α) (s : State α) :
    (init n M s).val.regs .nat [n] "r6_z"=some (fun i=>i.1.val) := by
  simp [init,State.setReg]

def firstStep (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r6_value"=some v)
    (line : s.regs .nat [n] "r6_z"=some (fun i=>i.1.val)) :
    {t : State α // run M (scatterStepBlock n)
      (s.setReg "r6_lane" .nat [] (fun _=>0))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,scalar,line,integralMod,ofFloat,toFloat]
  rfl

theorem scalar_overwritten (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r6_value"=some v)
    (line : s.regs .nat [n] "r6_z"=some (fun i=>i.1.val)) :
    (firstStep n M s v scalar line).val.regs .bf16 [] "r6_value"=none := by
  simp [firstStep,State.setReg]

theorem secondStep (n : Nat) (M : Algebra α) (s : State α)
    (absent : s.regs .bf16 [] "r6_value"=none) :
    run M (scatterStepBlock n) (s.setReg "r6_lane" .nat [] (fun _=>1))=none := by
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,integralMod,ofFloat,toFloat,absent]
  cases (s.regs .nat [n] "r6_z") <;> rfl

attribute [local irreducible] init firstStep in
theorem loop_fails (n : Nat) (M : Algebra α) (s : State α) (limit : Nat) (many : 1<limit) :
    range M "r6_lane" 0 limit 1 (scatterStepBlock n) (init n M s).val=none := by
  let ready := init n M s
  obtain ⟨v,scalar⟩ := init_scalar n M s
  let next := firstStep n M ready.val v scalar (init_line n M s)
  have missing := scalar_overwritten n M ready.val v scalar (init_line n M s)
  have runs : run M (scatterStepBlock n) ((init n M s).val.setReg "r6_lane" .nat [] (fun _=>0))=some next.val :=
    next.property
  have fails := secondStep n M next.val missing
  have zeroIn : 0<limit := by omega
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,zeroIn,if_true,runs,Nat.zero_add]
  change range M "r6_lane" 1 limit 1 (scatterStepBlock n) next.val=none
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,many,if_true,fails]
  rfl

attribute [local irreducible] init in
theorem scatter_fails (n : Nat) (M : Algebra α) (s : State α) :
    run M (scatterWidth n).surfaceBody s=none := by
  rw [scatterPieces,run_append,run_append]
  have starts := (init n M s).property
  rw [starts]
  have ended := loop_fails n M s 1536 (by decide)
  simp [run,step,Option.bind,evalOp_unfold,ended]

theorem original_fails (M : Algebra α) (s : State α) :
    run M VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs.Kernels.original.surfaceBody s=none := by
  have failed (t : State α) : run M stageOriginal6.surfaceBody t=none :=
    scatter_fails 32768 M t
  rw [original_source]
  simp only [List.append_assoc,run_append,failed,Option.bind_none]
  have none_bind {α β : Type} (value : Option α) : value.bind (fun _=>(none : Option β))=none := by
    cases value <;> rfl
  simp only [none_bind]

#axiomsClean original_fails
end
end VeriTile.Triton.FP.FusedDProbsPair
