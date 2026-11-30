import VeriTile.Triton.DSL
import VeriTile.Triton.Float.Structural
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.FA4Seqused.Absorb
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

variable {α : Type} [Inhabited α]

def scatterWidth (count : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  triton {
    r64_z = tl.arange($(count))
    r64_value = tl.cast(0.0, tl.bfloat16)
    for r64_lane in range($(96)) {
      r64_value = tl.where(tl.load($(candidate_vcat_4_ptr) + (r64_lane % $(96)), dtype=tl.int64) == ((r64_z / $(512)) % $(288)), r64_value + tl.load($(input1_ptr) + (((r64_lane % $(96)) * $(512)) + (r64_z % $(512))), dtype=tl.bfloat16), r64_value)
    }
    r64_value = r64_value.to(tl.bfloat16)
    r64_value = tl.broadcast_to(r64_value, [$(count)])
    tl.store($(candidate_vindex_put_ptr) + r64_z, r64_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r64_lane" (.constNat 0) (.constNat 96)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl


def init (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (scatterStartBlock n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,Option.bind,ofFloat,toFloat]
  rfl

theorem init_scalar (n : Nat) (M : Algebra α) (s : State α) :
    ∃ v, (init n M s).val.regs .bf16 [] "r64_value"=some v := by
  simp [init,State.setReg]

theorem init_line (n : Nat) (M : Algebra α) (s : State α) :
    (init n M s).val.regs .nat [n] "r64_z"=some (fun i=>i.1.val) := by
  simp [init,State.setReg]

def firstStep (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r64_value"=some v)
    (line : s.regs .nat [n] "r64_z"=some (fun i=>i.1.val)) :
    {t : State α // run M (scatterStepBlock n)
      (s.setReg "r64_lane" .nat [] (fun _=>0))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,scalar,line,integralMod,ofFloat,toFloat]
  rfl

theorem scalar_overwritten (n : Nat) (M : Algebra α) (s : State α)
    (v : Values α .bf16 [])
    (scalar : s.regs .bf16 [] "r64_value"=some v)
    (line : s.regs .nat [n] "r64_z"=some (fun i=>i.1.val)) :
    (firstStep n M s v scalar line).val.regs .bf16 [] "r64_value"=none := by
  simp [firstStep,State.setReg]

theorem secondStep (n : Nat) (M : Algebra α) (s : State α)
    (absent : s.regs .bf16 [] "r64_value"=none) :
    run M (scatterStepBlock n) (s.setReg "r64_lane" .nat [] (fun _=>1))=none := by
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Option.bind,integralMod,ofFloat,toFloat,absent]
  cases (s.regs .nat [n] "r64_z") <;> rfl

attribute [local irreducible] init firstStep in
theorem loop_fails (n : Nat) (M : Algebra α) (s : State α) (limit : Nat) (many : 1<limit) :
    range M "r64_lane" 0 limit 1 (scatterStepBlock n) (init n M s).val=none := by
  let ready := init n M s
  obtain ⟨v,scalar⟩ := init_scalar n M s
  let next := firstStep n M ready.val v scalar (init_line n M s)
  have missing := scalar_overwritten n M ready.val v scalar (init_line n M s)
  have runs : run M (scatterStepBlock n) ((init n M s).val.setReg "r64_lane" .nat [] (fun _=>0))=some next.val :=
    next.property
  have fails := secondStep n M next.val missing
  have zeroIn : 0<limit := by omega
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,zeroIn,if_true,runs,Nat.zero_add]
  change range M "r64_lane" 1 limit 1 (scatterStepBlock n) next.val=none
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_false,many,if_true,fails]
  rfl

attribute [local irreducible] init in
theorem scatter_fails (n : Nat) (M : Algebra α) (s : State α) :
    run M (scatterWidth n).surfaceBody s=none := by
  rw [scatterPieces,run_append,run_append]
  have starts := (init n M s).property
  rw [starts]
  have ended := loop_fails n M s 96 (by decide)
  simp [run,step,Option.bind,evalOp_unfold,ended]

#axiomsClean scatter_fails
end
end VeriTile.Triton.FP.FA4Seqused.Absorb
