import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.WeightsCandidate
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.SampleFolds

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200
attribute [local irreducible] TileShape.allIndices List.finRange

theorem packed_weights_cell (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (row : Fin 12288) (col : Fin 2048) (inBounds : row.val*2048+col.val<n) :
    ((execCandidate3 (witnessRest rest) n s).val.mem "candidate_vcat" (row.val*2048+col.val)).read .bf16=
      if row.val<6144 then (s.mem "candidate_vmul" (row.val*2048+col.val)).read .bf16
      else (s.mem "candidate_vmul_1" ((row.val-6144)*2048+col.val)).read .bf16 := by
  have hr := row.isLt
  have hc := col.isLt
  have quotient : (row.val*2048+col.val)/2048=row.val := by omega
  have rowIndex : ((row.val*2048+col.val)/2048)%12288=row.val := by omega
  have colIndex : (row.val*2048+col.val)%2048=col.val := by omega
  have sameCast (value : Carrier) :
      (profile (witnessRest rest)).cast none .bf16 .bf16 value = value := rfl
  simp only [execCandidate3]
  rw [PointwiseScratch.dense_at n "candidate_vcat" _ _ _ inBounds]
  simp only [Cell.read_same, ofFloat, toFloat, id_eq, integralMod, integralFloorDiv, Nat.sub_zero,
    rowIndex, colIndex, quotient, Nat.mod_eq_of_lt hr, sameCast]
  by_cases first : row.val < 6144
  · simp only [first, if_true, Nat.mod_eq_of_lt first]
    try rfl
  · have remaining : (row.val - 6144) % 6144 = row.val - 6144 := Nat.mod_eq_of_lt (by omega)
    simp only [first, if_false, remaining]
    try rfl

attribute [local irreducible] execCandidate3 in
theorem witnessPackedWeight (rest : Algebra Carrier) (t : TraceCandidate (witnessRest rest) initialState)
    (row : Fin 12288) (col : Fin 2048) :
    (t.s3.mem "candidate_vcat" (row.val*2048+col.val)).read .bf16 =
      if row.val<6144 then value16 (weigh (rawGate (row.val*2048+col.val)))
      else value16 (weigh (rawUp ((row.val-6144)*2048+col.val))) := by
  have hr := row.isLt
  have hc := col.isLt
  have stored := packed_weights_cell rest (2*12582912) t.s2 row col (by omega)
  have eq := Option.some.inj (t.r3.symm.trans (execCandidate3 (witnessRest rest) (2*12582912) t.s2).property)
  have sampled (i : Nat) (size : i<12582912) :
      (t.s2.mem "candidate_vmul" i).read .bf16=value16 (weigh (rawGate i)) ∧
      (t.s2.mem "candidate_vmul_1" i).read .bf16=value16 (weigh (rawUp i)) := by
    refine ⟨?_,?_⟩
    · rw [frameRunCandidate2 (witnessRest rest) t.s1 t.s2 t.r2 "candidate_vmul" i (Or.inl (by decide)),
          frameRunCandidate1 (witnessRest rest) t.s0 t.s1 t.r1 "candidate_vmul" i (Or.inl (by decide))]
      exact witnessWeightCandidate0 rest t i size
    · rw [frameRunCandidate2 (witnessRest rest) t.s1 t.s2 t.r2 "candidate_vmul_1" i (Or.inl (by decide))]
      exact witnessWeightCandidate1 rest t i size
  have obs := (congrArg (fun v : State Carrier=>(v.mem "candidate_vcat" (row.val*2048+col.val)).read .bf16) eq).trans stored
  by_cases half : row.val<6144
  · simp only [half,if_true] at obs ⊢
    exact obs.trans (sampled _ (by omega)).1
  · simp only [half,if_false] at obs ⊢
    exact obs.trans (sampled _ (by omega)).2

#axiomsClean packed_weights_cell
#axiomsClean witnessPackedWeight
end
end VeriTile.Triton.FP.MLPBackwardDX
