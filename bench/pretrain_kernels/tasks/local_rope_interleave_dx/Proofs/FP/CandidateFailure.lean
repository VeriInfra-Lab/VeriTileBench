import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
variable {α : Type} [Inhabited α]
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def scatterWidth (count : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  triton {
    r13_z = tl.arange($(count))
    r13_value = tl.cast(0.0, tl.bfloat16)
    for r13_lane in range($(128)) {
      r13_value = tl.where(tl.load($(candidate_vcat_ptr) + (r13_lane % $(128)), dtype=tl.int64) == (r13_z % $(128)), r13_value + tl.load($(input0_ptr) + ((((r13_z / $(262144)) % $(2)) * $(262144)) + (((r13_z / $(16384)) % $(16)) * $(16384)) + (((r13_z / $(128)) % $(128)) * $(128)) + (r13_lane % $(128))), dtype=tl.bfloat16), r13_value)
    }
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(count)])
    tl.store($(candidate_vindex_put_ptr) + r13_z, r13_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r13_lane" (.constNat 0) (.constNat 128)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl


def init (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (scatterStartBlock n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,Option.bind,ofFloat,toFloat]
  rfl

theorem init_scalar (n : Nat) (M : Algebra α) (s : State α) :
    ∃ v, (init n M s).val.regs .bf16 [] "r13_value"=some v := by
  simp [init,State.setReg]

theorem init_line (n : Nat) (M : Algebra α) (s : State α) :
    (init n M s).val.regs .nat [n] "r13_z"=some (fun i=>i.1.val) := by
  simp [init,State.setReg]

def firstStep (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r13_value"=some v)
    (line : s.regs .nat [n] "r13_z"=some (fun i=>i.1.val)) :
    {t : State α // run M (scatterStepBlock n)
      (s.setReg "r13_lane" .nat [] (fun _=>0))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,scalar,line,integralMod,ofFloat,toFloat]
  rfl

theorem scalar_overwritten (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r13_value"=some v)
    (line : s.regs .nat [n] "r13_z"=some (fun i=>i.1.val)) :
    (firstStep n M s v scalar line).val.regs .bf16 [] "r13_value"=none := by
  simp [firstStep,State.setReg]

theorem secondStep (n : Nat) (M : Algebra α) (s : State α)
    (absent : s.regs .bf16 [] "r13_value"=none) :
    run M (scatterStepBlock n) (s.setReg "r13_lane" .nat [] (fun _=>1))=none := by
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,integralMod,ofFloat,toFloat,absent]
  cases (s.regs .nat [n] "r13_z") <;> rfl

attribute [local irreducible] init firstStep in
theorem loop_fails (n : Nat) (M : Algebra α) (s : State α) (limit : Nat) (many : 1<limit) :
    range M "r13_lane" 0 limit 1 (scatterStepBlock n) (init n M s).val=none := by
  let ready := init n M s
  obtain ⟨v,scalar⟩ := init_scalar n M s
  let next := firstStep n M ready.val v scalar (init_line n M s)
  have missing := scalar_overwritten n M ready.val v scalar (init_line n M s)
  have runs : run M (scatterStepBlock n) ((init n M s).val.setReg "r13_lane" .nat [] (fun _=>0))=some next.val :=
    next.property
  have fails := secondStep n M next.val missing
  have zeroIn : 0<limit := by omega
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,zeroIn,if_true,runs,Nat.zero_add]
  change range M "r13_lane" 1 limit 1 (scatterStepBlock n) next.val=none
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,many,if_true,fails]
  rfl

attribute [local irreducible] init in
theorem scatter_fails (n : Nat) (M : Algebra α) (s : State α) :
    run M (scatterWidth n).surfaceBody s=none := by
  rw [scatterPieces,run_append,run_append]
  have starts := (init n M s).property
  rw [starts]
  have ended := loop_fails n M s 128 (by decide)
  simp [run,step,Option.bind,evalOp_unfold,ended]

theorem candidate_fails (M : Algebra α) (s : State α) :
    run M VeriTile.Bench.PretrainKernels.local_rope_interleave_dx.Kernels.candidate.surfaceBody s=none := by
  have failed (t : State α) : run M stageCandidate13.surfaceBody t=none :=
    scatter_fails 524288 M t
  rw [candidate_source]
  simp only [List.append_assoc,run_append,failed,Option.bind_none]
  have none_bind {α β : Type} (value : Option α) : value.bind (fun _=>(none : Option β))=none := by
    cases value <;> rfl
  simp only [none_bind]

#axiomsClean candidate_fails
end
end VeriTile.Triton.FP.RopeInterleaveDXPair
