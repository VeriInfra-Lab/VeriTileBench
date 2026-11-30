import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.Publish
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.GroupRun

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.Execution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open GroupAgreement (LiveParameters)

noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

def originalWrites : List (RegionName × Nat) :=
  GroupAgreement.originalWrites 0 ++ (GroupAgreement.originalWrites 1 ++ (GroupAgreement.originalWrites 2 ++
    (GroupAgreement.originalWrites 3 ++ [(("out" : RegionName), 131072)])))

def candidateWrites : List (RegionName × Nat) := GroupAgreement.candidateWrites ++ [(("out" : RegionName), 131072)]

theorem original_source :
    GroupAgreement.originalCode 0 ++ (GroupAgreement.originalCode 1 ++ (GroupAgreement.originalCode 2 ++
      (GroupAgreement.originalCode 3 ++ (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.source "vselect_scatter_11").surfaceBody))) =
        Kernels.original.surfaceBody := by
  rw [Publish.original_source,← StageSources.original_source]
  simp only [GroupAgreement.originalCode, MomentumBlocks.staged_source] <;> rfl

theorem candidate_source :
    GroupAgreement.candidateCode ++ (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.source "candidate_vadd").surfaceBody = Kernels.candidate.surfaceBody := by
  rw [Publish.candidate_source,← StageSources.candidate_source]
  rfl

def Processed (g : Fin 4) (s t : State Carrier) : Prop :=
  ∀ i : Fin 131072, i.val / 32768 ≤ g.val →
    (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val).read .bf16 =
      (t.mem "candidate_vadd" i.val).read .bf16

private theorem observations (g : Fin 4) (s u v : State Carrier)
    (before : ∀ i : Fin 131072, i.val / 32768 < g.val →
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16 =
        (v.mem "candidate_vadd" i.val).read .bf16)
    (same : ∀ i : Fin 32768,
      u.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) (g.val * 32768 + i.val) =
        v.mem "candidate_vadd" (g.val * 32768 + i.val))
    (other : ∀ i : Fin 131072, i.val / 32768 ≠ g.val →
      (u.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g) i.val).read .bf16 =
        (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g) i.val).read .bf16) :
    Processed g u v := by
  intro i inside
  by_cases selected : i.val / 32768 = g.val
  · let lane : Fin 32768 := ⟨i.val % 32768, Nat.mod_lt _ (by decide)⟩
    have addr : g.val * 32768 + lane.val = i.val := by
      change g.val * 32768 + i.val % 32768 = i.val
      rw [← selected,Nat.mul_comm]
      exact Nat.div_add_mod i.val 32768
    simpa only [addr] using congrArg (Cell.read .bf16) (same lane)
  · exact (other i selected).trans (before i (by omega))

private theorem keepsFuture (g : Fin 3) (s u t : State Carrier)
    (params : LiveParameters g.castSucc s t)
    (other : ∀ i : Fin 131072, i.val / 32768 ≠ g.castSucc.val →
      (u.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.result g.castSucc) i.val).read .bf16 =
        (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g.castSucc) i.val).read .bf16) :
    LiveParameters g.succ u t := by
  intro i within
  have after := within
  change g.val + 1 ≤ i.val / 32768 at after
  have different : i.val / 32768 ≠ g.castSucc.val := by
    change i.val / 32768 ≠ g.val
    omega
  rw [GroupAgreement.parameter_next g, other i different]
  exact params i (by change g.val ≤ i.val / 32768; omega)

private theorem laterZero (M : Algebra Carrier) (g : Fin 3) (s : State Carrier)
    (zero : VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.ZeroAfter M g.castSucc s) (i : Fin 131072)
    (after : g.succ.val ≤ i.val / 32768) :
    (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.previous g.succ) i.val).read .bf16 = VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.zeroWord M := by
  rw [VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.previous_step g]
  exact zero i (by
    change g.val + 1 ≤ i.val / 32768 at after
    change g.val < i.val / 32768
    omega)

private theorem processedBefore (g : Fin 3) (s t : State Carrier)
    (before : Processed g.castSucc s t) (i : Fin 131072) (other : i.val / 32768 < g.succ.val) :
    (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter.previous g.succ) i.val).read .bf16 =
      (t.mem "candidate_vadd" i.val).read .bf16 := by
  rw [GroupAgreement.parameter_next g]
  exact before i (by
    change i.val / 32768 < g.val + 1 at other
    change i.val / 32768 ≤ g.val
    omega)

private theorem keepGradients (g : Fin 4) (s u t : State Carrier)
    (frame : Frames (GroupAgreement.originalWrites g) s u)
    (same : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i) :
    ∀ i < 131072, u.mem "input0" i = t.mem "input0" i := by
  intro i inside
  exact (frame _ _ (GroupAgreement.name_outside i (GroupAgreement.gradients_kept g))).trans (same i inside)

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.executeWidth StageSources.originalStages StageSources.candidateStages
  GroupAgreement.originalCode GroupAgreement.candidateCode in
theorem execute (rest : Algebra Carrier) (limits : RegionName → Nat) (fits : GroupAgreement.Bounds limits)
    (output : 131072 ≤ limits "out") (s : State Carrier) :
    ∃ a b,
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits Kernels.original.surfaceBody s a ∧
      Trace (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits Kernels.candidate.surfaceBody s b ∧
      Frames originalWrites s a ∧ Frames candidateWrites s b ∧
      ∀ i : Fin 131072, a.mem "out" i.val = b.mem "out" i.val := by
  let M := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest
  have params0 : LiveParameters 0 s s := fun _ _ => rfl
  have input0 : ∀ i < 131072, s.mem "input0" i = s.mem "input0" i := fun _ _ => rfl
  obtain ⟨o0,c0,l0,r0,f0,g0,z0,same0,other0⟩ :=
    GroupAgreement.group_run rest limits 0 fits s s params0 input0 (fun impossible => (impossible rfl).elim)
  have obs0 : Processed 0 o0 c0 :=
    observations 0 s o0 c0 (fun _ impossible => (Nat.not_lt_zero _ impossible).elim) same0 other0
  have params1 : LiveParameters 1 o0 s := keepsFuture (0 : Fin 3) s o0 s params0 other0
  have input1 := keepGradients (0 : Fin 4) s o0 s f0 input0
  obtain ⟨o1,c1,l1,r1,f1,_,z1,same1,other1⟩ :=
    GroupAgreement.group_run rest limits 1 fits o0 s params1 input1
      (fun _ i after => laterZero M (0 : Fin 3) o0 z0 i after)
  have c1Same : c1 = c0 := Option.some.inj (r1.ran.symm.trans r0.ran)
  rw [c1Same] at same1
  have obs1 : Processed 1 o1 c0 :=
    observations 1 o0 o1 c0 (processedBefore (0 : Fin 3) o0 c0 obs0) same1 other1
  have params2 : LiveParameters 2 o1 s := keepsFuture (1 : Fin 3) o0 o1 s params1 other1
  have input2 := keepGradients (1 : Fin 4) o0 o1 s f1 input1
  obtain ⟨o2,c2,l2,r2,f2,_,z2,same2,other2⟩ :=
    GroupAgreement.group_run rest limits 2 fits o1 s params2 input2
      (fun _ i after => laterZero M (1 : Fin 3) o1 z1 i after)
  have c2Same : c2 = c0 := Option.some.inj (r2.ran.symm.trans r0.ran)
  rw [c2Same] at same2
  have obs2 : Processed 2 o2 c0 :=
    observations 2 o1 o2 c0 (processedBefore (1 : Fin 3) o1 c0 obs1) same2 other2
  have params3 : LiveParameters 3 o2 s := keepsFuture (2 : Fin 3) o1 o2 s params2 other2
  have input3 := keepGradients (2 : Fin 4) o1 o2 s f2 input2
  obtain ⟨o3,c3,l3,r3,f3,_,_,same3,other3⟩ :=
    GroupAgreement.group_run rest limits 3 fits o2 s params3 input3
      (fun _ i after => laterZero M (2 : Fin 3) o2 z2 i after)
  have c3Same : c3 = c0 := Option.some.inj (r3.ran.symm.trans r0.ran)
  rw [c3Same] at same3
  have obs3 : Processed 3 o3 c0 :=
    observations 3 o2 o3 c0 (processedBefore (2 : Fin 3) o2 c0 obs2) same3 other3
  let a := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.execute M "vselect_scatter_11" o3
  let b := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.execute M "candidate_vadd" c0
  have publishOld : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.source "vselect_scatter_11").surfaceBody o3 a.val :=
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.trace M "vselect_scatter_11" o3 limits (fits.epilogue 3).resultFits output
  have publishNew : Trace M limits (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.source "candidate_vadd").surfaceBody c0 b.val :=
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.trace M "candidate_vadd" c0 limits fits.candidateResult output
  have f4 : Frames [("out",131072)] o3 a.val := by
    intro r i outside
    exact VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.frame M 131072 "vselect_scatter_11" o3 r i (outside ("out",131072) (by simp))
  have g4 : Frames [("out",131072)] c0 b.val := by
    intro r i outside
    exact VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.frame M 131072 "candidate_vadd" c0 r i (outside ("out",131072) (by simp))
  refine ⟨a.val,b.val,?_,?_,f0.append (f1.append (f2.append (f3.append f4))),g0.append g4,?_⟩
  · exact Eq.mp (congrArg (fun code => Trace M limits code s a.val) original_source)
      (l0.concat (l1.concat (l2.concat (l3.concat publishOld))))
  · exact Eq.mp (congrArg (fun code => Trace M limits code s b.val) candidate_source)
      (r0.concat publishNew)
  · intro i
    rw [VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.word_at M 131072 "vselect_scatter_11" o3 i (Nat.le_refl _),
      VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish.word_at M 131072 "candidate_vadd" c0 i (Nat.le_refl _)]
    exact congrArg (Cell.mk .bf16) (obs3 i (by have := i.isLt; omega))

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.Execution
