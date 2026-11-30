import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessQueryRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep38
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep39
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep40
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep41
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep42
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep43
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep44

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessQueryRotation

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (bounds region write_frame keep bind_trace)
open NormalizationWords

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private def ports : List (String × Nat) :=
  [("vmm_1", 393216), ("vmul_11", 65536), ("vmul_12", 65536), ("vsub", 65536), ("vmul_13", 65536), ("vmul_14", 65536), ("vadd_4", 65536), ("vcat", 131072)]

private def Fits (scratch : String) : Prop :=
  ∀ (name : String) (n : Nat), (name, n) ∈ ports → n ≤ bounds (region scratch name)

private theorem original_fits : Fits "" := by
  intro name n member
  have covered : ports.all (fun p => decide (p.2 ≤ bounds (region "" p.1))) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp covered (name,n) member)

private theorem candidate_fits : Fits "candidate_" := by
  intro name n member
  have covered : ports.all (fun p => decide (p.2 ≤ bounds (region "candidate_" p.1))) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp covered (name,n) member)


attribute [local irreducible] QueryRotaryStep38.evaluate in
private theorem step38 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep38.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_11") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_11"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep38.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep38.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep38.safe scratch stem M 65536 s bounds
      (fits "vmm_1" 393216 (by decide)) (Nat.le_refl _) (fits "vmul_11" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_11") 65536 (fun _ => bf plus16) :=
    words38 scratch stem M 65536 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_11"), 65536)] s next.val :=
    write_frame (QueryRotaryStep38.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep39.evaluate in
private theorem step39 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep39.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_12") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_12"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep39.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep39.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep39.safe scratch stem M 65536 s bounds
      (fits "vmm_1" 393216 (by decide)) (Nat.le_refl _) (fits "vmul_12" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_12") 65536 (fun _ => bf plus16) :=
    words39 scratch stem M 65536 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_12"), 65536)] s next.val :=
    write_frame (QueryRotaryStep39.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep40.evaluate in
private theorem step40 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmul_11") 65536 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vmul_12") 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep40.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vsub") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vsub"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep40.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep40.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep40.safe scratch stem M 65536 s bounds
      (fits "vmul_11" 65536 (by decide)) (fits "vmul_12" 65536 (by decide)) (Nat.le_refl _) (fits "vsub" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vsub") 65536 (fun _ => bf plus16) :=
    QueryRotaryStep40.words scratch stem M 65536 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vsub"), 65536)] s next.val :=
    write_frame (QueryRotaryStep40.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep41.evaluate in
private theorem step41 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep41.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_13") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_13"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep41.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep41.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep41.safe scratch stem M 65536 s bounds
      (fits "vmm_1" 393216 (by decide)) (Nat.le_refl _) (fits "vmul_13" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_13") 65536 (fun _ => bf plus16) :=
    words41 scratch stem M 65536 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_13"), 65536)] s next.val :=
    write_frame (QueryRotaryStep41.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep42.evaluate in
private theorem step42 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep42.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_14") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_14"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep42.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep42.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep42.safe scratch stem M 65536 s bounds
      (fits "vmm_1" 393216 (by decide)) (Nat.le_refl _) (fits "vmul_14" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_14") 65536 (fun _ => bf plus16) :=
    words42 scratch stem M 65536 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_14"), 65536)] s next.val :=
    write_frame (QueryRotaryStep42.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep43.evaluate in
private theorem step43 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmul_13") 65536 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vmul_14") 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep43.code scratch stem 65536).surfaceBody s t ∧
      MemoryAs t (region scratch "vadd_4") 65536 (fun _ => bf plus16) ∧
      Frames [((region scratch "vadd_4"), 65536)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep43.evaluate scratch stem M 65536 s
  have ran : Trace (model M) bounds (QueryRotaryStep43.code scratch stem 65536).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep43.safe scratch stem M 65536 s bounds
      (fits "vmul_13" 65536 (by decide)) (fits "vmul_14" 65536 (by decide)) (Nat.le_refl _) (fits "vadd_4" 65536 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vadd_4") 65536 (fun _ => bf plus16) :=
    QueryRotaryStep43.words scratch stem M 65536 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vadd_4"), 65536)] s next.val :=
    write_frame (QueryRotaryStep43.frame scratch stem M 65536 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] QueryRotaryStep44.evaluate in
private theorem step44 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vsub") 65536 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vadd_4") 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (QueryRotaryStep44.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vcat") 131072 (fun _ => bf plus16) ∧
      Frames [((region scratch "vcat"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := QueryRotaryStep44.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (QueryRotaryStep44.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, QueryRotaryStep44.safe scratch stem M 131072 s bounds
      (fits "vsub" 65536 (by decide)) (fits "vadd_4" 65536 (by decide)) (Nat.le_refl _) (fits "vcat" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vcat") 131072 (fun _ => bf plus16) :=
    QueryRotaryStep44.words scratch stem M 131072 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vcat"), 131072)] s next.val :=
    write_frame (QueryRotaryStep44.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


private def code (scratch : String) (stem : Nat → String) : List ComputeStmt :=
  ((QueryRotaryStep38.code scratch (stem 38) 65536).surfaceBody) ++
      ((QueryRotaryStep39.code scratch (stem 39) 65536).surfaceBody) ++
      ((QueryRotaryStep40.code scratch (stem 40) 65536).surfaceBody) ++
      ((QueryRotaryStep41.code scratch (stem 41) 65536).surfaceBody) ++
      ((QueryRotaryStep42.code scratch (stem 42) 65536).surfaceBody) ++
      ((QueryRotaryStep43.code scratch (stem 43) 65536).surfaceBody) ++
      ((QueryRotaryStep44.code scratch (stem 44) 131072).surfaceBody)

def writes (scratch : String) : List (RegionName × Nat) :=
  [((region scratch "vmul_11"), 65536), ((region scratch "vmul_12"), 65536), ((region scratch "vsub"), 65536), ((region scratch "vmul_13"), 65536), ((region scratch "vmul_14"), 65536), ((region scratch "vadd_4"), 65536), ((region scratch "vcat"), 131072)]

private theorem execute (scratch : String) (stem : Nat → String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (latent : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0)))))
    :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (code scratch stem) s t ∧
      MemoryAs t (region scratch "vcat") 131072 (fun _ => bf plus16) ∧ Frames (writes scratch) s t := by
  obtain ⟨s38, ran38, words38, frame38⟩ :=
    step38 scratch (stem 38) rest fits s latent
  obtain ⟨s39, ran39, words39, frame39⟩ :=
    step39 scratch (stem 39) rest fits s38 (keep frame38 (by simp [region]) latent)
  obtain ⟨s40, ran40, words40, frame40⟩ :=
    step40 scratch (stem 40) rest fits s39 (keep frame39 (by simp [region]) words38) words39
  obtain ⟨s41, ran41, words41, frame41⟩ :=
    step41 scratch (stem 41) rest fits s40 (keep (frame38.append (frame39.append frame40)) (by simp [region]) latent)
  obtain ⟨s42, ran42, words42, frame42⟩ :=
    step42 scratch (stem 42) rest fits s41 (keep (frame38.append (frame39.append (frame40.append frame41))) (by simp [region]) latent)
  obtain ⟨s43, ran43, words43, frame43⟩ :=
    step43 scratch (stem 43) rest fits s42 (keep frame42 (by simp [region]) words41) words42
  obtain ⟨s44, ran44, words44, frame44⟩ :=
    step44 scratch (stem 44) rest fits s43 (keep (frame41.append (frame42.append frame43)) (by simp [region]) words40) words43
  exact ⟨s44, (ran38.concat (ran39.concat (ran40.concat (ran41.concat (ran42.concat (ran43.concat ran44)))))), words44, (frame38.append (frame39.append (frame40.append (frame41.append (frame42.append (frame43.append frame44))))))⟩

private def originalStems : Nat → String
  | 38 => "r38"
  | 39 => "r39"
  | 40 => "r40"
  | 41 => "r41"
  | 42 => "r42"
  | 43 => "r43"
  | 44 => "r44"
  | _ => ""

private theorem original_source : code "" originalStems = (local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 203).take 35 := by
  unfold code originalStems
  rw [QueryRotaryStep38.original_source, QueryRotaryStep39.original_source, QueryRotaryStep40.original_source, QueryRotaryStep41.original_source, QueryRotaryStep42.original_source, QueryRotaryStep43.original_source, QueryRotaryStep44.original_source] <;> rfl

theorem original (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "vmm_1" 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 203).take 35) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧ Frames (writes "") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "" originalStems rest original_fits s latent
  exact ⟨t, bind_trace ran original_source, data, frame⟩


private def candidateStems : Nat → String
  | 38 => "r35"
  | 39 => "r36"
  | 40 => "r37"
  | 41 => "r38"
  | 42 => "r39"
  | 43 => "r40"
  | 44 => "r41"
  | _ => ""

private theorem candidate_source : code "candidate_" candidateStems = (local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 186).take 35 := by
  unfold code candidateStems
  rw [QueryRotaryStep38.candidate_source, QueryRotaryStep39.candidate_source, QueryRotaryStep40.candidate_source, QueryRotaryStep41.candidate_source, QueryRotaryStep42.candidate_source, QueryRotaryStep43.candidate_source, QueryRotaryStep44.candidate_source] <;> rfl

theorem candidate (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 186).take 35) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧ Frames (writes "candidate_") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "candidate_" candidateStems rest candidate_fits s latent
  exact ⟨t, bind_trace ran candidate_source, data, frame⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessQueryRotation
