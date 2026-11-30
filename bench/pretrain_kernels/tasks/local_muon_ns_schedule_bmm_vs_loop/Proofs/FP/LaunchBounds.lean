import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.DeclaredLayout

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.LaunchBounds

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Outside)
open DeclaredLayout (interface)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 23000000

theorem capacities (limits : RegionName → Nat) (vals : interface.Inputs)
    (valid : interface.InBounds limits vals) :
    GroupAgreement.Bounds limits ∧ 131072 ≤ limits "out" := by
  have allocated {r : RegionName} {n : Nat} (known : (r,n) ∈ DeclaredLayout.available) : n ≤ limits r :=
    DeclaredLayout.capacity limits vals valid (r,n) known
  constructor
  · constructor
    · intro g
      fin_cases g <;> constructor <;> apply allocated <;> decide
    · intro g
      fin_cases g <;> constructor <;> apply allocated <;> decide
    · constructor <;> apply allocated <;> decide
    · intro g k
      fin_cases g <;> fin_cases k <;> constructor <;> apply allocated <;> decide
    · intro k
      fin_cases k <;> constructor <;> apply allocated <;> decide
    · intro g
      fin_cases g <;> constructor <;> apply allocated <;> decide
    · exact allocated (by decide)
    · exact allocated (by decide)
    · exact allocated (by decide)
    · exact allocated (by decide)
    · exact allocated (by decide)
  · exact allocated (by decide)

private theorem writable_output : (("out" : RegionName), 131072) ∈ DeclaredLayout.writable := by decide

private theorem old_group_declared (g : Fin 4) :
    (GroupAgreement.originalWrites g).all (fun w => decide (w ∈ DeclaredLayout.writable)) = Bool.true := by
  fin_cases g <;> decide

private theorem new_group_declared :
    GroupAgreement.candidateWrites.all (fun w => decide (w ∈ DeclaredLayout.writable)) = Bool.true := by decide

private theorem all_member {l : List (RegionName × Nat)}
    (all : l.all (fun w => decide (w ∈ DeclaredLayout.writable)) = Bool.true)
    {w : RegionName × Nat} (member : w ∈ l) : w ∈ DeclaredLayout.writable :=
  of_decide_eq_true (List.all_eq_true.mp all w member)

theorem original_outside {vals : interface.Inputs} {region : RegionName} {address : Nat}
    (safe : interface.Outside vals region address) : Outside Execution.originalWrites region address := by
  intro w member
  have window : w ∈ DeclaredLayout.writable := by
    simp only [Execution.originalWrites,List.mem_append,List.mem_singleton] at member
    rcases member with first | second | third | fourth | out
    · exact all_member (old_group_declared 0) first
    · exact all_member (old_group_declared 1) second
    · exact all_member (old_group_declared 2) third
    · exact all_member (old_group_declared 3) fourth
    · simpa only [out] using writable_output
  exact DeclaredLayout.outside vals region address safe w window

theorem candidate_outside {vals : interface.Inputs} {region : RegionName} {address : Nat}
    (safe : interface.Outside vals region address) : Outside Execution.candidateWrites region address := by
  intro w member
  simp only [Execution.candidateWrites,List.mem_append,List.mem_singleton] at member
  have window : w ∈ DeclaredLayout.writable := by
    rcases member with group | out
    · exact all_member new_group_declared group
    · simpa only [out] using writable_output
  exact DeclaredLayout.outside vals region address safe w window

#axiomsClean capacities
#axiomsClean original_outside
#axiomsClean candidate_outside

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.LaunchBounds
