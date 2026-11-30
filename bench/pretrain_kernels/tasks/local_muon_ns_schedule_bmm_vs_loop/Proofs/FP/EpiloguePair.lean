import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.EpilogueAgreement

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000

def candidateEpilogueWrites : List (RegionName × Nat) :=
  [("candidate_vmul",131072),("candidate_vadd",131072)]

structure EpilogueResult (M : Algebra Carrier) (b : RegionName → Nat) (g : Fin 4)
    (s t left right : State Carrier) : Prop where
  originalTrace : Trace M b (EpilogueAgreement.originalCode g) s left
  candidateTrace : Trace M b EpilogueAgreement.candidateCode t right
  originalFrame : Frames (EpilogueAgreement.originalWrites g) s left
  candidateFrame : Frames candidateEpilogueWrites t right
  output : ∀ i : Fin 32768,
    left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) (g.val * 32768 + i.val) =
      right.mem "candidate_vadd" (g.val * 32768 + i.val)
  offGroup : ∀ i : Fin 131072, i.val / 32768 ≠ g.val →
    left.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val =
      Cell.mk .bf16 ((s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16)

attribute [local irreducible] EpilogueAgreement.candidateResultAt in
theorem paired_epilogue (M : Algebra Carrier) (b : RegionName → Nat) (g : Fin 4)
    (s t : State Carrier) (oldFits : EpilogueAgreement.Bounds b g)
    (parameterFits : 131072 ≤ b "parameter0")
    (decayFits : 131072 ≤ b "candidate_vmul")
    (polyFits : 131072 ≤ b "candidate_vbaddbmm_19")
    (resultFits : 131072 ≤ b "candidate_vadd")
    (identity : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (coefficients : ∀ i : Fin 32768,
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) (g.val * 32768 + i.val)).read .bf16 =
        (t.mem "parameter0" (g.val * 32768 + i.val)).read .bf16)
    (poly : ∀ i < 32768, s.mem (OriginalEpilogueArithmetic.polynomial g) i =
      t.mem "candidate_vbaddbmm_19" (g.val * 32768 + i)) :
    ∃ left right, EpilogueResult M b g s t left right := by
  have certified := EpilogueAgreement.original_group M b g oldFits s t identity coefficients poly
  unfold EpilogueAgreement.OriginalGroupOutcome at certified
  obtain ⟨left,ran,frame,written,other⟩ := certified
  refine ⟨left,EpilogueAgreement.candidateResultAt M 131072 t,?_⟩
  constructor
  · exact ran
  · exact EpilogueAgreement.candidate_trace M b t parameterFits decayFits polyFits resultFits
  · exact frame
  · unfold candidateEpilogueWrites
    exact EpilogueAgreement.candidate_frame M t
  · exact written
  · exact other

#axiomsClean paired_epilogue

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement
