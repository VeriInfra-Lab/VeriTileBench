import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Range

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped BigOperators

abbrev SortInput {α : Type} [Inhabited α] (s : State α) (flags : Lane→Bool) : Prop :=
  ∀ i : Lane, (s.mem "vwhere" i.val).read .int=Int.ofNat (marker flags i)

def rankValues {α : Type} (n : Nat) (flags : Lane→Bool) (cur : Nat) : Values α .int [n,127] :=
  fun i=>Int.ofNat (rankPrefix flags i.2.1 cur)

structure SortRegisters where
  row : RegName
  lane : RegName
  data : RegName
  rank : RegName
  other : RegName
  selected : RegName
  count : RegName
  cutoff : RegName

structure RankReady {α : Type} [Inhabited α] (n : Nat) (r : SortRegisters) (s : State α)
    (flags : Lane→Bool) (cur : Nat) : Prop where
  input : SortInput s flags
  row : s.regs .nat [n] r.row=some (fun i=>i.1.val)
  lane : s.regs .nat [127] r.lane=some (fun i=>i.1.val)
  data : s.regs .int [1,127] r.data=some (fun i=>Int.ofNat (marker flags i.2.1))
  rank : s.regs .int [n,127] r.rank=some (rankValues n flags cur)

theorem rank_arithmetic (flags : Lane→Bool) (lane : Lane) (cur : Nat) (inside : cur<127) :
    Int.ofNat (rankPrefix flags lane cur) +
      (if (Int.ofNat (marker flags (laneMod cur)) < Int.ofNat (marker flags lane)) ∨
          (marker flags (laneMod cur)=marker flags lane ∧ cur<lane.val) then 1 else 0) =
    Int.ofNat (rankPrefix flags lane (cur+1)) := by
  have mod : (laneMod cur).val=cur := Nat.mod_eq_of_lt inside
  rw [rankPrefix_succ]
  simp only [key_lt,mod,Nat.cast_add,Int.ofNat_lt]
  split <;> simp_all

#axiomsClean rank_arithmetic

end
end VeriTile.Triton.FP.MTPBoundary
