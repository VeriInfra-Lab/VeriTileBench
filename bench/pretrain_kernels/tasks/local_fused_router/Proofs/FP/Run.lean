import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.Finish
namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch
open StableTopKScratch (Trace Frames Window)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000

private theorem reference_code :
    VeriTile.Bench.PretrainKernels.local_fused_router.Kernels.original.surfaceBody =
      plainPrepareCode originalScratch ++ chooseOriginal ++ finishOriginal := by
  rw [original_source]
  simp only [plainPrepareCode,chooseOriginal,finishOriginal,List.append_assoc] <;> rfl

private theorem candidate_code :
    VeriTile.Bench.PretrainKernels.local_fused_router.Kernels.candidate.surfaceBody =
      (fusedSigmoid fusedScratch).surfaceBody ++ chooseCandidate ++ finishCandidate := by
  rw [candidate_source]
  simp only [chooseCandidate,finishCandidate,
← fusedStage0_exact, ← fusedStage1_exact, ← fusedStage2_exact, ← fusedStage3_exact, ← fusedStage4_exact, ← fusedStage5_exact, ← fusedStage6_exact, ← fusedStage7_exact, ← fusedStage8_exact, ← fusedStage9_exact,List.append_assoc]

def originalWrites : List Window := [
  (("literal_nan" : RegionName),1),
  (("vsigmoid" : RegionName),32768),
  (("visnan" : RegionName),32768),
  (("vwhere" : RegionName),32768),
  (("vsort_value" : RegionName),32768),
  (("vsort_index" : RegionName),32768),
  (("vgather" : RegionName),1536),
  (("vsum_1" : RegionName),256),
  (("vadd" : RegionName),256),
  (("vdiv" : RegionName),1536),
  (("vmul" : RegionName),1536),
  (("vscatter" : RegionName),32768),
  (("out" : RegionName),32768)]

def candidateWrites : List Window := [
  (("candidate_vsigmoid" : RegionName),32768),
  (("candidate_vsort_value" : RegionName),32768),
  (("candidate_vsort_index" : RegionName),32768),
  (("candidate_vgather" : RegionName),1536),
  (("candidate_vsum_1" : RegionName),256),
  (("candidate_vadd" : RegionName),256),
  (("candidate_vdiv" : RegionName),1536),
  (("candidate_vmul" : RegionName),1536),
  (("candidate_vscatter" : RegionName),32768),
  (("out" : RegionName),32768)]

structure Execution (rest : Algebra Value32) (b : RegionName→Nat) (s x y : State Value32) : Prop where
  reference : Trace (selected rest) b VeriTile.Bench.PretrainKernels.local_fused_router.Kernels.original.surfaceBody s x
  candidate : Trace (selected rest) b VeriTile.Bench.PretrainKernels.local_fused_router.Kernels.candidate.surfaceBody s y
  same : Agree 32768 x y "out" "out"
  originalFrame : Frames originalWrites s x
  candidateFrame : Frames candidateWrites s y

theorem execute (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (lb : Bounds Bool.false originalScratch b) (rb : Bounds Bool.false fusedScratch b) :
    ∃ x y, Execution rest b s x y := by
  obtain ⟨a,z,start⟩ := prepare rest b s lb rb
  obtain ⟨w,v,chosen⟩ := select rest b a z lb rb start.plainScores start.cleanScores
  obtain ⟨x,y,outcome⟩ := finish rest b w v lb rb chosen.scores chosen.indices
  refine ⟨x,y,?_,?_,outcome.output,?_,?_⟩
  · rw [reference_code]
    exact start.reference.concat (chosen.reference.concat outcome.reference)
  · rw [candidate_code]
    exact start.candidate.concat (chosen.candidate.concat outcome.candidate)
  · exact start.referenceFrame.append (chosen.originalFrame.append outcome.originalFrame)
  · exact start.candidateFrame.append (chosen.candidateFrame.append outcome.candidateFrame)

#axiomsClean execute
end
end VeriTile.Triton.FP.FusedRoute.Exact
