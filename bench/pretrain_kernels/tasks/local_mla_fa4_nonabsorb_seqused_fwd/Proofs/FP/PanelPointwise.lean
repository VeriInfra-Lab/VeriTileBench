import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelPointwise

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section

structure Form (n : Nat) where
  lane : RegName
  value : RegName
  output : Region .bf16
  rhs : ComputeExpr .bf16 [n]
  distinct : lane ≠ value

def expression (n : Nat) (body : List ComputeStmt) : ComputeExpr .bf16 [n] :=
  match body with
  | .assign d sh _ e :: _ =>
    if hd : d = .bf16 then
      if hs : sh = [n] then hd ▸ hs ▸ e else .alg (.ref .bf16 [n] "")
    else .alg (.ref .bf16 [n] "")
  | _ => .alg (.ref .bf16 [n] "")

def axes {n : Nat} (p : Form n) (s : State Word) : State Word :=
  s.setReg p.lane .nat [n] (fun i => i.1.val)

private def start {n : Nat} (p : Form n) : List ComputeStmt :=
  [.assign .nat [n] p.lane (.alg (.arange n)), .assign .bf16 [n] p.value p.rhs]

private def finish {n : Nat} (p : Form n) : List ComputeStmt :=
  let v := Op.ref .bf16 [n] p.value
  [.assign .bf16 [n] p.value (.alg (.castFloat .bf16 .bf16 (.withPrecision .bf16 .fp32 v))),
   .assign .bf16 [n] p.value (.alg v),
   .store .bf16 [n] (.region p.output (.ref .nat [n] p.lane)) (.alg v) .none]

def code {n : Nat} (p : Form n) : List ComputeStmt := start p ++ finish p

private def prepared {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) :=
  (axes p s).setReg p.value .bf16 [n] v

def result {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) : State Word :=
  (TileShape.allIndices [n]).foldl
    (fun t i => t.write (Region.cast p.output) i.1.val (.mk .bf16 (v i))) (prepared p s v)

private theorem start_run (M : Algebra Word) {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n])
    (read : evalExpr (model M) p.rhs (axes p s) = some v) :
    run (model M) (start p) s = some (prepared p s v) := by
  unfold start prepared axes at *
  simp [run,step,evalExpr,evalOp_unfold,read]

private theorem reset_value {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) :
    (prepared p s v).setReg p.value .bf16 [n] v = prepared p s v := by
  unfold prepared
  cases s
  simp only [axes, State.setReg]
  congr 1
  funext d sh reg
  by_cases h : reg = p.value <;> simp [h]

private theorem value_ready {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) :
    (prepared p s v).regs .bf16 [n] p.value = some v := by simp [prepared]

private theorem lanes_ready {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) :
    (prepared p s v).regs .nat [n] p.lane = some (fun i => i.1.val) := by simp [prepared,axes,p.distinct]

private theorem same_cast (M : Algebra Word) (x : Word) :
    (model M).cast none .bf16 .bf16 x = x := rfl

theorem ran (M : Algebra Word) {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n])
    (read : evalExpr (model M) p.rhs (axes p s) = some v) :
    run (model M) (code p) s = some (result p s v) := by
  rw [code, run_append, start_run M p s v read]
  change run (model M) (finish p) (prepared p s v) = _
  simp [finish,result,run,step,evalExpr,evalOp_unfold,same_cast,value_ready,reset_value,lanes_ready,
    store,Region.cast,ofFloat,toFloat]

theorem safe (M : Algebra Word) {n : Nat} (p : Form n) (b : RegionName → Nat) (s : State Word)
    (v : Values Word .bf16 [n]) (read : evalExpr (model M) p.rhs (axes p s) = some v)
    (safeRead : Safety.safeExpr (model M) b (axes p s) p.rhs) (fit : n ≤ b (Region.cast p.output)) :
    Safety.traceSafeList (model M) b (code p) s := by
  have first : Trace (model M) b (start p) s (prepared p s v) := by
    refine ⟨start_run M p s v read, ?_⟩
    unfold axes at safeRead read
    simp [start,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeOp.eq_def,
      step,evalExpr,evalOp_unfold,Safety.safeMask,Safety.safeAddress,Safety.safeCompute,safeRead,read]
  have last : Safety.traceSafeList (model M) b (finish p) (prepared p s v) := by
    simp [finish,Safety.traceSafeList,Safety.stepSafe,Safety.safeCompute,Safety.safeExpr,
      Safety.safeOp.eq_def,Safety.safeMask,Safety.safeAddress,Safety.addressSafe,Safety.maskActive,
      step,evalExpr,evalOp_unfold,same_cast,value_ready,reset_value,lanes_ready,store,Region.cast,ofFloat,toFloat]
    intro i
    exact i.isLt.trans_le fit
  exact (first.concat ⟨by
    have h := ran M p s v read
    rw [code, run_append, first.ran] at h
    exact h, last⟩).safe

theorem readback {n : Nat} (p : Form n) (s : State Word) (v : Values Word .bf16 [n]) (i : Fin n) :
    (result p s v).mem (Region.cast p.output) i = .mk .bf16 (v (i,PUnit.unit)) := by
  exact FP.PointwiseScratch.dense_at n _ _ _ i i.isLt

#axiomsClean ran
#axiomsClean safe
#axiomsClean readback
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelPointwise
