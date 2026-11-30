import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Prefixes

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

def reorderCode : List ComputeStmt :=
  stageCandidate4.surfaceBody ++ stageCandidate5.surfaceBody ++ stageCandidate6.surfaceBody

def NegativeRegion (s : State Word) (region : RegionName) : Prop :=
  ∀ i : Fin 524288, (s.mem region i.val).read .bf16=store16 minus16

attribute [local irreducible] runCandidate3 in
theorem cast_inputs_at (n : Nat) (fits : n ≤ 524288)
    (rest : Algebra Word) (b : RegionName → Nat) (size : Capacities b)
    (output : n ≤ b "candidate_vto_copy_1") (s : State Word)
    (input : ∀ i, (s.mem "input0" i).read .real = negativeInput) :
    ∃ t, Trace (profile rest) b (widthCandidate3 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vto_copy_1" i.val).read .bf16 = store16 minus16 := by
  let e := runCandidate3 rest n s
  exact ⟨e.val, ⟨e.property, safeCandidate3 rest n s b size.input fits output⟩,
    fun i => read_bfloat (readCandidate3 rest n s i (input _))⟩

theorem cast_inputs (rest : Algebra Word) (b : RegionName → Nat) (size : Capacities b)
    (s : State Word) (input : ∀ i, (s.mem "input0" i).read .real = negativeInput) :
    ∃ t, Trace (profile rest) b stageCandidate3.surfaceBody s t ∧ NegativeRegion t "candidate_vto_copy_1" := by
  rw [← widthCandidate3_exact]
  exact cast_inputs_at 524288 (Nat.le_refl _) rest b size size.candidateCast s input

attribute [local irreducible] runCandidate6 in
theorem reorder (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) (s : State Word)
    (neg : NegativeRegion s "candidate_vto_copy_1") :
    ∃ out, Trace (profile rest) b reorderCode s out ∧ NegativeRegion out "candidate_vto_copy_1" := by
  obtain ⟨s4,t4,f4⟩ := executeRank4 rest s b size.route size.sortedValues
  obtain ⟨s5,t5,f5⟩ := executeRank5 rest s4 b size.route size.sortedIndices
  let p6 := runCandidate6 rest 256 s5
  have t6 : Trace (profile rest) b stageCandidate6.surfaceBody s5 p6.val := by
    rw [← widthCandidate6_exact]
    exact ⟨p6.property,safeCandidate6 rest 256 s5 b size.sortedIndices (by decide) size.tokenIndices⟩
  refine ⟨p6.val,t4.concat (t5.concat t6),?_⟩
  intro i
  rw [frameCandidate6 rest 256 s5 "candidate_vto_copy_1" i.val (Or.inl (by decide)),
      f5 "candidate_vto_copy_1" i.val (Or.inl (by decide)),f4 "candidate_vto_copy_1" i.val (Or.inl (by decide))]
  exact neg i

attribute [local irreducible] runCandidate7 in
theorem gather_at (n : Nat) (fits : n ≤ 524288)
    (rest : Algebra Word) (b : RegionName → Nat) (size : Capacities b)
    (output : n ≤ b "candidate_vindex_select") (s : State Word)
    (neg : NegativeRegion s "candidate_vto_copy_1") :
    ∃ t, Trace (profile rest) b (widthCandidate7 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vindex_select" i.val).read .bf16 = store16 minus16 := by
  let e := runCandidate7 rest n s
  refine ⟨e.val, ⟨e.property,
    safeCandidate7 rest n s b size.candidateCast size.tokenIndices fits output⟩, ?_⟩
  intro i
  exact read_bfloat (readCandidate7 rest n s i (store16 minus16)
    (neg ⟨_, gatheredAddress_bound s i.val⟩))

theorem gather (rest : Algebra Word) (b : RegionName → Nat) (size : Capacities b)
    (s : State Word) (neg : NegativeRegion s "candidate_vto_copy_1") :
    ∃ t, Trace (profile rest) b stageCandidate7.surfaceBody s t ∧ NegativeRegion t "candidate_vindex_select" := by
  rw [← widthCandidate7_exact]
  exact gather_at 524288 (Nat.le_refl _) rest b size size.gathered s neg

attribute [local irreducible] runCandidate9 in
theorem write_positive_at (n : Nat) (positive : 0 < n) (fits : n ≤ 524288)
    (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) (outLimit : n ≤ b "out") (s : State Word)
    (selected : s.mem "candidate_vscatter_add" 0=Cell.mk .bf16 (store16 plus16)) :
    ∃ out, Trace (profile rest) b (widthCandidate9 n).surfaceBody s out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let e := runCandidate9 rest n s
  have trace : Trace (profile rest) b (widthCandidate9 n).surfaceBody s e.val := by
    exact ⟨e.property,safeCandidate9 rest n s b size.accumulated fits outLimit⟩
  let first : Fin n := ⟨0, positive⟩
  have lane : tokenAddress first.val=0 := by
    change tokenAddress 0 = 0
    decide +kernel
  exact ⟨e.val,trace,readCandidate9 rest n s first (store16 plus16)
    (by rw [lane]; exact read_bfloat selected)⟩

theorem write_positive (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) (s : State Word)
    (selected : s.mem "candidate_vscatter_add" 0=Cell.mk .bf16 (store16 plus16)) :
    ∃ out, Trace (profile rest) b stageCandidate9.surfaceBody s out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  rw [← widthCandidate9_exact]
  exact write_positive_at 524288 (by decide) (Nat.le_refl _) rest b size size.out s selected

#axiomsClean cast_inputs_at
#axiomsClean gather_at
#axiomsClean cast_inputs
#axiomsClean reorder
#axiomsClean gather
#axiomsClean write_positive

end
end VeriTile.Triton.FP.PermutePair
