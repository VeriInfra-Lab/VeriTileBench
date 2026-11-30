import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.LaterMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MomentumPrefix
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open LaterMomentum (previous next computed input)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 17000000

def originalCode (g : Fin 4) : List ComputeStmt :=
  StageSources.originalStages[g.val * 25]! ++
    (StageSources.originalStages[g.val * 25 + 1]! ++ StageSources.originalStages[g.val * 25 + 2]!)

def candidateCode : List ComputeStmt := StageSources.candidateStages[0]! ++ StageSources.candidateStages[1]!

def originalWrites (g : Fin 4) : List (RegionName × Nat) := [(computed g,32768),(next g,131072),(input g,32768)]

def candidateWrites : List (RegionName × Nat) := [("candidate_vlerp",131072),("candidate_vlerp_1",131072)]

private def backedCandidate (width : Nat) : List ComputeStmt :=
  (FirstMomentum.candidateCode width).surfaceBody ++ (SecondMomentum.candidateCode width).surfaceBody

private def writtenCandidate (width : Nat) : List (RegionName × Nat) :=
  [("candidate_vlerp",width),("candidate_vlerp_1",width)]

def candidateResultAt (M : Algebra Carrier) (width : Nat) (s : State Carrier) : State Carrier :=
  (SecondMomentum.runCandidate M width (FirstMomentum.runCandidate M width s).val).val

abbrev candidateResult (M : Algebra Carrier) := candidateResultAt M 131072

def zeroWord (M : Algebra Carrier) : Carrier := M.cast none .real .bf16 (M.literal none .real 0.0)

def ZeroAfter (M : Algebra Carrier) (g : Fin 4) (s : State Carrier) : Prop :=
  ∀ i : Fin 131072, g.val < i.val / 32768 → (s.mem (next g) i.val).read .bf16 = zeroWord M

theorem previous_step (g : Fin 3) : previous g.succ = next g.castSucc := by fin_cases g <;> decide
theorem input_ne_previous (g : Fin 4) : input g ≠ previous g := by fin_cases g <;> decide
theorem input_ne_next (g : Fin 4) : input g ≠ next g := by fin_cases g <;> decide
theorem previous_ne_computed (g : Fin 4) : previous g ≠ computed g := by fin_cases g <;> decide

structure Bounds (b : RegionName → Nat) (g : Fin 4) : Prop where
  gradientFits : 131072 ≤ b "input0"
  previousFits : 131072 ≤ b (previous g)
  computedFits : 32768 ≤ b (computed g)
  nextFits : 131072 ≤ b (next g)
  inputFits : 32768 ≤ b (input g)

def LaterGroupOutcome (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (s t : State Carrier) (small fullWidth : Nat)
    (code : List ComputeStmt) (written : List (RegionName × Nat)) : Prop :=
  ∃ u, Trace M limits code s u ∧ Frames written s u ∧
    (∀ i : Fin fullWidth, g.val < i.val / 32768 → (u.mem (next g) i.val).read .bf16 = zeroWord M) ∧
    ∀ i < small, u.mem (input g) i =
      (candidateResultAt M fullWidth t).mem "candidate_vlerp_1" (g.val * 32768 + i)

attribute [local irreducible] FirstMomentum.runCandidate SecondMomentum.runCandidate in
private theorem candidate_trace_at (M : Algebra Carrier) (bounds : RegionName → Nat)
    (s : State Carrier) (width : Nat) (fits : width ≤ 131072)
    (gradients : 131072 ≤ bounds "input0") (stored : 131072 ≤ bounds "candidate_vlerp")
    (inputsFit : width ≤ bounds "candidate_vlerp_1") :
    Trace M bounds (backedCandidate width) s (candidateResultAt M width s) ∧
      Frames (writtenCandidate width) s (candidateResultAt M width s) := by
  let a := FirstMomentum.runCandidate M width s
  let b := SecondMomentum.runCandidate M width a.val
  have first : Trace M bounds (FirstMomentum.candidateCode width).surfaceBody s a.val :=
    ⟨a.property,FirstMomentum.safeCandidate M width s bounds fits gradients (fits.trans stored)⟩
  have second : Trace M bounds (SecondMomentum.candidateCode width).surfaceBody a.val b.val :=
    ⟨b.property,SecondMomentum.safeCandidate M width a.val bounds fits gradients stored inputsFit⟩
  refine ⟨first.concat second,?_⟩
  intro r i outside
  exact (SecondMomentum.frameCandidate M width a.val r i
    (outside ("candidate_vlerp_1",width) (by simp [writtenCandidate]))).trans
    (FirstMomentum.frameCandidate M width s r i (outside ("candidate_vlerp",width) (by simp [writtenCandidate])))

attribute [local irreducible] StageSources.candidateStages candidateResultAt in
theorem candidate_trace (M : Algebra Carrier) (bounds : RegionName → Nat) (s : State Carrier)
    (gradients : 131072 ≤ bounds "input0") (stored : 131072 ≤ bounds "candidate_vlerp")
    (inputFits : 131072 ≤ bounds "candidate_vlerp_1") :
    Trace M bounds candidateCode s (candidateResult M s) ∧ Frames candidateWrites s (candidateResult M s) := by
  obtain ⟨ran,frame⟩ := candidate_trace_at M bounds s 131072 (Nat.le_refl _) gradients stored inputFits
  have source : backedCandidate 131072 = candidateCode :=
    congrArg₂ List.append FirstMomentum.candidate_source SecondMomentum.candidate_source
  exact ⟨Eq.mp (congrArg (fun c => Trace M bounds c s (candidateResult M s)) source) ran,frame⟩

#axiomsClean candidate_trace

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks
