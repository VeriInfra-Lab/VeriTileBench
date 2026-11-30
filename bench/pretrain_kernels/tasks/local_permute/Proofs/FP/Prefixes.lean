import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.DenseFacts
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.RankTail0
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.RankTail1
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.RankTail4
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.RankTail5
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Scatter2
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Scatter8

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

structure Capacities (b : RegionName→Nat) : Prop where
  input : 524288≤b "input0"
  scores : 32768≤b "parameter0"
  out : 524288≤b "out"
  originalCast : 524288≤b "vto_copy_1"
  topValues : 256≤b "candidate_vtopk_value"
  topIndices : 256≤b "candidate_vtopk_index"
  route : 32768≤b "candidate_vscatter"
  candidateCast : 524288≤b "candidate_vto_copy_1"
  sortedValues : 32768≤b "candidate_vsort_value"
  sortedIndices : 32768≤b "candidate_vsort_index"
  tokenIndices : 256≤b "candidate_vremainder"
  gathered : 524288≤b "candidate_vindex_select"
  accumulated : 524288≤b "candidate_vscatter_add"

theorem read_bfloat {s : State Word} {r : RegionName} {i : Nat} {w : Word}
    (stored : s.mem r i=Cell.mk .bf16 w) : (s.mem r i).read .bf16=w := by
  rw [stored]
  simp [Cell.read]

def prefixCode : List ComputeStmt :=
  stageCandidate0.surfaceBody ++ stageCandidate1.surfaceBody ++ stageCandidate2.surfaceBody

theorem prefix_trace (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) :
    ∃ u, Trace (profile rest) b prefixCode sample u ∧
      ∀ i, (u.mem "input0" i).read .real=negativeInput := by
  obtain ⟨s0,t0,f0⟩ := executeRank0 rest sample b size.scores size.topValues
  obtain ⟨s1,t1,f1⟩ := executeRank1 rest s0 b size.scores size.topIndices
  obtain ⟨s2,t2,f2⟩ := scatter2Execution rest s1 b size.topIndices size.route
  refine ⟨s2,t0.concat (t1.concat t2),?_⟩
  intro i
  rw [f2 "input0" i (Or.inl (by decide)),f1 "input0" i (Or.inl (by decide)),f0 "input0" i (Or.inl (by decide))]
  exact initialWord i

#axiomsClean prefix_trace

end
end VeriTile.Triton.FP.PermutePair
