import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNewtonRound
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateOutput

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateWhole

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (carryRead)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

def normalizedPorts : List Window :=
  (CandidatePrefix.requiredPorts.map fun r => (r,107712)) ++ ([
    ("candidate_vlinalg_vector_norm",3), ("candidate_vclamp_min",3), ("candidate_vdiv",107712)] : List Window)

def requiredPorts : List Window :=
  normalizedPorts ++
    (([0,1,2,3,4] : List (Fin 5)).flatMap fun k =>
      (CandidateNewtonRound.input k,107712) :: CandidateNewtonRound.writes k) ++
    CandidateOutput.requiredPorts.map (fun r => (r,107712))

def code (wide : Bool) : List ComputeStmt :=
  CandidateNormalization.code wide ++
  ((CandidateNewtonRound.stages 0).flatten ++
  ((CandidateNewtonRound.stages 1).flatten ++
  ((CandidateNewtonRound.stages 2).flatten ++
  ((CandidateNewtonRound.stages 3).flatten ++
  ((CandidateNewtonRound.stages 4).flatten ++
  CandidateOutput.code (CandidateNormalization.columns wide))))))

theorem narrow_source : code Bool.false = local_muon_fused_vs_loop.Kernels.candidate.surfaceBody := by
  rw [← local_muon_fused_vs_loop.StageSources.candidate_source]
  simp only [code, CandidateNormalization.narrow_source, CandidateNormalization.columns,
    if_false, Bool.false_eq_true, CandidateNewtonRound.narrow_source, CandidateOutput.narrow_source]
  rfl

theorem wide_source : code Bool.true = local_muon_fused_vs_loop_wide.Kernels.candidate.surfaceBody := by
  rw [← local_muon_fused_vs_loop_wide.StageSources.candidate_source]
  simp only [code, CandidateNormalization.wide_source, CandidateNormalization.columns,
    if_true, CandidateNewtonRound.wide_source, CandidateOutput.wide_source]
  rfl

theorem run_candidate (rest : Algebra Word) (b : RegionName → Nat) (wide : Bool) (s : State Word)
    (fits : ∀ w ∈ requiredPorts, w.2 ≤ b w.1)
    (input : ∀ i < 107712, s.mem "input0" i = Cell.mk .bf16 (store16 gradient))
    (param : ∀ i < 107712, s.mem "parameter0" i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (code wide) s t ∧
      ∀ i < 107712, t.mem "out" i = Cell.mk .bf16 (store16 candidateUpdate) := by
  have prefixFits (r : RegionName) (inside : r ∈ CandidatePrefix.requiredPorts) : 107712 ≤ b r := by
    apply fits (r,107712)
    simp only [requiredPorts, normalizedPorts, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨r,inside,rfl⟩)))
  have lay : CandidateNormalization.columns wide = 136 ∨ CandidateNormalization.columns wide = 264 := by
    cases wide <;> decide
  obtain ⟨normalized, normTrace, normWords, normFrame⟩ :=
    CandidateNormalization.run_normalization rest b wide s prefixFits
      (fits ("candidate_vlinalg_vector_norm",3) (by simp [requiredPorts, normalizedPorts]))
      (fits ("candidate_vclamp_min",3) (by simp [requiredPorts, normalizedPorts]))
      (fits ("candidate_vdiv",107712) (by simp [requiredPorts, normalizedPorts])) input
  have roundFits (k : Fin 5) (w : Window)
      (inside : w ∈ (CandidateNewtonRound.input k,107712) :: CandidateNewtonRound.writes k) :
      w.2 ≤ b w.1 := by
    apply fits w
    simp only [requiredPorts,List.mem_append]
    refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨k, ?_, inside⟩))
    fin_cases k <;> decide
  have outFits (r : RegionName) (inside : r ∈ CandidateOutput.requiredPorts) : 107712 ≤ b r := by
    apply fits (r,107712)
    simp only [requiredPorts,List.mem_append]
    exact Or.inr (List.mem_map_of_mem inside)
  obtain ⟨after0, trace0, words0, frame0⟩ :=
    CandidateNewtonRound.run_round 0 rest b normalized (roundFits 0) (repeatGrowth 0 candidateStart)
      normWords (gram_products 0).1 (CandidateNewtonRound.residual_product 0)
  obtain ⟨after1, trace1, words1, frame1⟩ :=
    CandidateNewtonRound.run_round 1 rest b after0 (roundFits 1) (repeatGrowth 1 candidateStart)
      words0 (gram_products 1).1 (CandidateNewtonRound.residual_product 1)
  obtain ⟨after2, trace2, words2, frame2⟩ :=
    CandidateNewtonRound.run_round 2 rest b after1 (roundFits 2) (repeatGrowth 2 candidateStart)
      words1 (gram_products 2).1 (CandidateNewtonRound.residual_product 2)
  obtain ⟨after3, trace3, words3, frame3⟩ :=
    CandidateNewtonRound.run_round 3 rest b after2 (roundFits 3) (repeatGrowth 3 candidateStart)
      words2 (gram_products 3).1 (CandidateNewtonRound.residual_product 3)
  obtain ⟨after4, trace4, words4, frame4⟩ :=
    CandidateNewtonRound.run_round 4 rest b after3 (roundFits 4) (repeatGrowth 4 candidateStart)
      words3 (gram_products 4).1 (CandidateNewtonRound.residual_product 4)

  have carried := normFrame.append
    (frame0.append (frame1.append (frame2.append (frame3.append frame4))))
  have paramRead := carryRead carried (r := "parameter0") (by decide) param
  obtain ⟨t, published, outputs, _⟩ := CandidateOutput.run_output rest b
    (CandidateNormalization.columns wide) lay after4 outFits paramRead words4
  refine ⟨t, ?_, outputs⟩
  exact normTrace.concat (trace0.concat (trace1.concat (trace2.concat (trace3.concat (trace4.concat published)))))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean run_candidate

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateWhole
