import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedDMergingPair
open VeriTile Triton FP.Structural
variable {α : Type} [Inhabited α]
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def referenceScatterWidth (count : Nat) : ComputeKernel :=
  let vsort_1_index_ptr : RegionName := "vsort_1_index"
  let vsum_3_ptr : RegionName := "vsum_3"
  let vindex_put_ptr : RegionName := "vindex_put"
  triton {
    r16_z = tl.arange($(count))
    r16_value = 0.0
    for r16_lane in range($(1536)) {
      r16_value = tl.where(tl.load($(vsort_1_index_ptr) + (r16_lane % $(32768)), dtype=tl.int64) == r16_z, r16_value + tl.load($(vsum_3_ptr) + r16_lane, dtype=tl.float32), r16_value)
    }
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(count)])
    tl.store($(vindex_put_ptr) + r16_z, r16_value)
  }

def referenceStartBlock (count : Nat) := (referenceScatterWidth count).surfaceBody.take 2
def referenceTail (count : Nat) := (referenceScatterWidth count).surfaceBody.drop 2
def referenceStepBlock (count : Nat) : List ComputeStmt :=
  match (referenceTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def referenceFinishBlock (count : Nat) := (referenceTail count).drop 1
theorem referenceScatterPieces (count : Nat) : (referenceScatterWidth count).surfaceBody =
    referenceStartBlock count ++ [.forRangeDyn "r16_lane" (.constNat 0) (.constNat 1536)
      (.constNat 1) (referenceStepBlock count)] ++ referenceFinishBlock count := rfl


def init (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (referenceStartBlock n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [referenceStartBlock,referenceScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ComputeDType.eraseDType,State.setReg,numeric,bop,Option.bind,ofFloat,toFloat]
  rfl

theorem init_scalar (n : Nat) (M : Algebra α) (s : State α) :
    ∃ v, (init n M s).val.regs .real [] "r16_value"=some v := by
  simp [init,State.setReg]

theorem init_line (n : Nat) (M : Algebra α) (s : State α) :
    (init n M s).val.regs .nat [n] "r16_z"=some (fun i=>i.1.val) := by
  simp [init,State.setReg]

def firstStep (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .real [])
    (scalar : s.regs .real [] "r16_value"=some v)
    (line : s.regs .nat [n] "r16_z"=some (fun i=>i.1.val)) :
    {t : State α // run M (referenceStepBlock n)
      (s.setReg "r16_lane" .nat [] (fun _=>0))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [referenceStepBlock,referenceTail,referenceScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ComputeDType.eraseDType,State.setReg,numeric,numericEq,bop,Option.bind,scalar,line,integralMod,ofFloat,toFloat]
  rfl

theorem scalar_overwritten (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .real [])
    (scalar : s.regs .real [] "r16_value"=some v)
    (line : s.regs .nat [n] "r16_z"=some (fun i=>i.1.val)) :
    (firstStep n M s v scalar line).val.regs .real [] "r16_value"=none := by
  simp [firstStep,State.setReg]

theorem secondStep (n : Nat) (M : Algebra α) (s : State α)
    (absent : s.regs .real [] "r16_value"=none) :
    run M (referenceStepBlock n) (s.setReg "r16_lane" .nat [] (fun _=>1))=none := by
  simp [referenceStepBlock,referenceTail,referenceScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,ComputeDType.eraseDType,State.setReg,numeric,numericEq,bop,Option.bind,integralMod,ofFloat,toFloat,absent]
  cases (s.regs .nat [n] "r16_z") <;> rfl

attribute [local irreducible] init firstStep in
theorem loop_fails (n : Nat) (M : Algebra α) (s : State α) (limit : Nat) (many : 1<limit) :
    range M "r16_lane" 0 limit 1 (referenceStepBlock n) (init n M s).val=none := by
  let ready := init n M s
  obtain ⟨v,scalar⟩ := init_scalar n M s
  let next := firstStep n M ready.val v scalar (init_line n M s)
  have missing := scalar_overwritten n M ready.val v scalar (init_line n M s)
  have runs : run M (referenceStepBlock n) ((init n M s).val.setReg "r16_lane" .nat [] (fun _=>0))=some next.val :=
    next.property
  have fails := secondStep n M next.val missing
  have zeroIn : 0<limit := by omega
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,zeroIn,if_true,runs,Nat.zero_add]
  change range M "r16_lane" 1 limit 1 (referenceStepBlock n) next.val=none
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,many,if_true,fails]
  rfl

attribute [local irreducible] init in
theorem scatter_fails (n : Nat) (M : Algebra α) (s : State α) :
    run M (referenceScatterWidth n).surfaceBody s=none := by
  rw [referenceScatterPieces,run_append,run_append]
  have starts := (init n M s).property
  rw [starts]
  have ended := loop_fails n M s 1536 (by decide)
  simp [run,step,Option.bind,evalOp_unfold,ended]

theorem original_fails (M : Algebra α) (s : State α) :
    run M VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.Kernels.original.surfaceBody s=none := by
  have failed (t : State α) : run M stageOriginal16.surfaceBody t=none :=
    scatter_fails 32768 M t
  rw [original_source]
  simp only [List.append_assoc,run_append,failed,Option.bind_none]
  have none_bind {α β : Type} (value : Option α) : value.bind (fun _=>(none : Option β))=none := by
    cases value <;> rfl
  simp only [none_bind]

#axiomsClean original_fails
end
end VeriTile.Triton.FP.FusedDMergingPair
