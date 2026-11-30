import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)

theorem single_loop {α : Type} [Inhabited α] (M : Algebra α) (b : RegionName→Nat)
    (name : RegName) (body : List ComputeStmt) (s t : State α)
    (ran : Trace M b body (s.setReg name .nat [] (fun _=>0)) t) :
    Trace M b [.forRangeDyn name (.constNat 0) (.constNat 1) (.constNat 1) body] s t := by
  apply Trace.rangeStmt
  · rw [range.eq_1]
    simp only [Nat.one_ne_zero,if_false,Nat.zero_lt_one,if_true,ran.ran]
    change range M name 1 1 1 body t=some t
    rw [range.eq_1]
    simp
  · rw [Safety.rangeSafe.eq_1]
    simp only [Nat.one_ne_zero,if_false,Nat.zero_lt_one,if_true,ran.ran]
    refine ⟨ran.safe,?_⟩
    rw [Safety.rangeSafe.eq_1]
    simp

#axiomsClean single_loop
end VeriTile.Triton.FP.NonAbsorbWideScore
