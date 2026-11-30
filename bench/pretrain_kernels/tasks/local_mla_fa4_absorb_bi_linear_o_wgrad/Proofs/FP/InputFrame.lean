import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.PrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StaticRegionFrame (avoidsRegion run_preserves)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def avoids (region : RegionName) : ComputeStmt → Bool
  | .forRangeDyn _ _ _ _ body => body.all (avoidsRegion region)
  | stmt => avoidsRegion region stmt

private theorem range_frame {α : Type} [Inhabited α] (M : Algebra α)
    (region : RegionName) (address : Nat) (index : RegName) (start stop stride : Nat)
    (body : List ComputeStmt) (checked : body.all (avoidsRegion region) = Bool.true)
    (s t : State α) (ran : range M index start stop stride body s = some t) :
    t.mem region address = s.mem region address := by
  rw [range] at ran
  by_cases zero : stride = 0
  · simp only [zero, if_true, Option.some.injEq] at ran
    cases ran
    rfl
  · by_cases active : start < stop
    · simp only [zero, if_false, active, if_true] at ran
      let indexed := s.setReg index .nat [] (fun _ => start)
      change (run M body indexed >>= range M index (start + stride) stop stride body) = some t at ran
      cases next : run M body indexed with
      | none => simp [next] at ran
      | some u =>
        have remaining : range M index (start + stride) stop stride body u = some t := by
          simpa [next] using ran
        have head := run_preserves M checked next address
        exact (range_frame M region address index (start + stride) stop stride body checked u t remaining).trans head
    · simp only [zero, active, if_false, Option.some.injEq] at ran
      cases ran
      rfl
termination_by stop - start
decreasing_by omega

private theorem flat_step {α : Type} [Inhabited α] (M : Algebra α)
    (region : RegionName) (address : Nat) (stmt : ComputeStmt) (s t : State α)
    (ran : step M stmt s = some t) (checked : avoidsRegion region stmt = Bool.true) :
    t.mem region address = s.mem region address := by
  have flat : [stmt].all (avoidsRegion region) = Bool.true := by simp [checked]
  have singleton : run M [stmt] s = some t := by simp [run,ran]
  exact run_preserves M flat singleton address

private theorem step_frame {α : Type} [Inhabited α] (M : Algebra α)
    (region : RegionName) (address : Nat) (stmt : ComputeStmt) (s t : State α)
    (safe : avoids region stmt = Bool.true) (ran : step M stmt s = some t) :
    t.mem region address = s.mem region address := by
  cases stmt
  case forRangeDyn index start stop stride body =>
    simp only [step] at ran
    cases first : evalOp M none start s <;> simp [first] at ran
    cases last : evalOp M none stop s <;> simp [last] at ran
    cases spacing : evalOp M none stride s <;> simp [spacing] at ran
    exact range_frame M region address index _ _ _ body safe s t ran
  all_goals
    exact flat_step M region address _ s t ran (by simpa only [avoids] using safe)

theorem preserved {α : Type} [Inhabited α] (M : Algebra α) (region : RegionName) (address : Nat)
    (code : List ComputeStmt) (checked : code.all (avoids region) = Bool.true)
    (s t : State α) (ran : run M code s = some t) :
    t.mem region address = s.mem region address := by
  induction code generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at ran
    cases ran
    rfl
  | cons stmt tail ih =>
    rw [run] at ran
    cases middle : step M stmt s with
    | none => simp [middle] at ran
    | some u =>
      simp only [middle] at ran
      have head := List.all_eq_true.mp checked stmt (List.mem_cons_self ..)
      have remain := List.all_eq_true.mpr (fun next present =>
        List.all_eq_true.mp checked next (List.mem_cons_of_mem _ present))
      exact (ih remain u ran).trans (step_frame M region address stmt s u head middle)

theorem original_input {α : Type} [Inhabited α] (M : Algebra α) (s t : State α)
    (ran : run M (Kernels.original.surfaceBody.take 312) s = some t) (address : Nat) :
    t.mem "input1" address = s.mem "input1" address :=
  preserved M "input1" address _ (by decide +kernel) s t ran

theorem candidate_input {α : Type} [Inhabited α] (M : Algebra α) (s t : State α)
    (ran : run M (Kernels.candidate.surfaceBody.take 425) s = some t) (address : Nat) :
    t.mem "input1" address = s.mem "input1" address :=
  preserved M "input1" address _ (by decide +kernel) s t ran

#axiomsClean original_input
#axiomsClean candidate_input

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame
