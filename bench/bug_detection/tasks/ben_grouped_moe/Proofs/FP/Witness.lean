import bench.bug_detection.tasks.ben_grouped_moe.Proofs.FP.CandidateFailure
import bench.bug_detection.tasks.ben_grouped_moe.IO
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.ben_grouped_moe.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.GroupedMoE (original_body candidate_returns_none)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def bounds (r : RegionName) : Nat :=
  if r="packed_token" ∨ r="packed_weight" then 16 else FP.MoETopKRenorm.bounds r

abbrev vals : (IO.FP.io Carrier).Inputs := FP.MoETopKRenorm.vals

abbrev sample := FP.MoETopKRenorm.witnessState

theorem typed : (IO.FP.io Carrier).InputCells vals sample := FP.MoETopKRenorm.witness_typed

private theorem older_bounds (r : RegionName) : FP.MoETopKRenorm.bounds r≤bounds r := by
  by_cases h : r="packed_token" ∨ r="packed_weight"
  · rcases h with h|h <;> subst r <;> decide +kernel
  · rw [bounds,if_neg h]

theorem bounded : (IO.FP.io Carrier).InBounds bounds vals := by
  have old := FP.MoETopKRenorm.bounded
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    have buffers : (IO.FP.io Carrier).buffers =
        (FP.MoETopKRenorm.interface Carrier).buffers ++ (["packed_token", "packed_weight"] : List RegionName) := rfl
    have registered : r ∉ (FP.MoETopKRenorm.interface Carrier).buffers := by
      intro present
      apply outside
      rw [buffers]
      exact List.mem_append.mpr (Or.inl present)
    have ordinary : ¬ (r="packed_token" ∨ r="packed_weight") := by
      rintro (h|h) <;> subst r <;> exact outside (by decide)
    rw [bounds,if_neg ordinary]
    exact old.1 r registered
  · intro i j active
    exact Nat.lt_of_lt_of_le (old.2.1 i j active) (older_bounds _)
  · intro o j active
    exact Nat.lt_of_lt_of_le (old.2.2.1 o j active) (older_bounds _)
  · intro k j _
    fin_cases k
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_index"
      simpa only [show bounds "route_index"=96 by decide +kernel,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
        using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_score"
      simpa only [show bounds "route_score"=96 by decide +kernel,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
        using j.1.isLt
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j<bounds "route_prob"
      simpa only [show bounds "route_prob"=96 by decide +kernel,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
        using j.1.isLt
    · change TileIndex [16] at j
      change TileShape.linearIndex [16] j<bounds "packed_token"
      simpa only [show bounds "packed_token"=16 by decide +kernel,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
        using j.1.isLt
    · change TileIndex [16] at j
      change TileShape.linearIndex [16] j<bounds "packed_weight"
      simpa only [show bounds "packed_weight"=16 by decide +kernel,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
        using j.1.isLt

def originalJob (rest : Algebra Carrier) : Invocation Carrier :=
  { kernel := Kernels.original, backend := FP.MoETopKRenorm.profile rest, pids := fun _=>0 }

def candidateJob (M : Algebra Carrier) : Invocation Carrier :=
  { kernel := Kernels.candidate, backend := M, pids := fun _=>0 }

theorem original_runs (rest : Algebra Carrier) :
    ScheduleSafe bounds [originalJob rest] sample ∧ ∃ t, runSchedule [originalJob rest] sample=some t := by
  have valid : FP.MoETopKRenorm.Bounds bounds := by constructor <;> decide +kernel
  obtain ⟨t,ran,safe,_⟩ := FP.MoETopKRenorm.run_source rest Bool.false bounds valid
    ((originalJob rest).initial sample) (FP.MoETopKRenorm.witness_sample (originalJob rest))
  refine ⟨?_,t,?_⟩
  · simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,originalJob,original_body,FP.MoETopKRenorm.program] using safe
  · simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,originalJob,original_body,FP.MoETopKRenorm.program] using ran

theorem candidate_fails (M : Algebra Carrier) (s : State Carrier) : runSchedule [candidateJob M] s=none := by
  simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec,candidateJob]
  exact candidate_returns_none _ _

#axiomsClean typed
#axiomsClean bounded
#axiomsClean original_runs
#axiomsClean candidate_fails
end
end VeriTile.Bench.BugDetection.ben_grouped_moe.FPWitness
