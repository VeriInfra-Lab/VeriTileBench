import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section

theorem range_end (m : Algebra Word) (n : RegName) (body : List ComputeStmt) (s : State Word) :
    range m n 1 1 1 body s = some s := by
  rw [range]
  simp

theorem signed_range_end (m : Algebra Word) (n : RegName) (body : List ComputeStmt) (s : State Word) :
    rangeInt m n 1 1 1 body s = some s := by
  rw [rangeInt]
  simp

theorem range_single (m : Algebra Word) (n : RegName) (body : List ComputeStmt) (s : State Word) :
    range m n 0 1 1 body s = run m body (s.setReg n .nat [] (fun _ => 0)) := by
  rw [range]
  simp only [Nat.one_ne_zero, if_false, Nat.zero_lt_succ, if_true]
  cases h : run m body (s.setReg n .nat [] (fun _ => 0)) with
  | none => rfl
  | some t => exact range_end m n body t

theorem signed_range_single (m : Algebra Word) (n : RegName) (body : List ComputeStmt) (s : State Word) :
    rangeInt m n 0 1 1 body s = run m body (s.setReg n .int [] (fun _ => 0)) := by
  rw [rangeInt]
  norm_num
  cases h : run m body (s.setReg n .int [] (fun _ => 0)) with
  | none => rfl
  | some t => exact signed_range_end m n body t

theorem range_end_safe (m : Algebra Word) (b : RegionName → Nat) (n : RegName)
    (body : List ComputeStmt) (s : State Word) : Safety.rangeSafe m b n 1 1 1 body s := by
  rw [Safety.rangeSafe]
  simp

theorem signed_range_end_safe (m : Algebra Word) (b : RegionName → Nat) (n : RegName)
    (body : List ComputeStmt) (s : State Word) : Safety.rangeIntSafe m b n 1 1 1 body s := by
  rw [Safety.rangeIntSafe]
  simp

theorem range_single_safe (m : Algebra Word) (b : RegionName → Nat) (n : RegName)
    (body : List ComputeStmt) (s : State Word) :
    Safety.rangeSafe m b n 0 1 1 body s ↔
      Safety.traceSafeList m b body (s.setReg n .nat [] (fun _ => 0)) := by
  rw [Safety.rangeSafe]
  simp only [Nat.one_ne_zero, if_false, Nat.zero_lt_succ, if_true, Nat.zero_add]
  cases h : run m body (s.setReg n .nat [] (fun _ => 0)) with
  | none => simp
  | some t => exact and_iff_left (range_end_safe m b n body t)

theorem signed_range_single_safe (m : Algebra Word) (b : RegionName → Nat) (n : RegName)
    (body : List ComputeStmt) (s : State Word) :
    Safety.rangeIntSafe m b n 0 1 1 body s ↔
      Safety.traceSafeList m b body (s.setReg n .int [] (fun _ => 0)) := by
  rw [Safety.rangeIntSafe]
  norm_num
  cases h : run m body (s.setReg n .int [] (fun _ => 0)) with
  | none => exact fun _ => trivial
  | some t => exact fun _ => signed_range_end_safe m b n body t

#axiomsClean range_single
#axiomsClean signed_range_single
#axiomsClean range_single_safe
#axiomsClean signed_range_single_safe
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
