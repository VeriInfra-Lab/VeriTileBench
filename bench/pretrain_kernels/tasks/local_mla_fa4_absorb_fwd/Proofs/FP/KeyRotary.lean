import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep45
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep46
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep47
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep48
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep49
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep50
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotaryStep51

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyRotary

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
  [("vmm_2", 147456), ("vmul_15", 8192), ("vmul_16", 8192), ("vsub_1", 8192), ("vmul_17", 8192), ("vmul_18", 8192), ("vadd_5", 8192), ("vcat_1", 16384)]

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


attribute [local irreducible] KeyRotaryStep45.evaluate in
private theorem step45 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep45.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_15") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_15"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep45.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep45.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep45.safe scratch stem M 8192 s bounds
      (fits "vmm_2" 147456 (by decide)) (Nat.le_refl _) (fits "vmul_15" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_15") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep45.words scratch stem M 8192 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_15"), 8192)] s next.val :=
    write_frame (KeyRotaryStep45.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep46.evaluate in
private theorem step46 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep46.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_16") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_16"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep46.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep46.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep46.safe scratch stem M 8192 s bounds
      (fits "vmm_2" 147456 (by decide)) (Nat.le_refl _) (fits "vmul_16" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_16") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep46.words scratch stem M 8192 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_16"), 8192)] s next.val :=
    write_frame (KeyRotaryStep46.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep47.evaluate in
private theorem step47 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmul_15") 8192 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vmul_16") 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep47.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vsub_1") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vsub_1"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep47.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep47.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep47.safe scratch stem M 8192 s bounds
      (fits "vmul_15" 8192 (by decide)) (fits "vmul_16" 8192 (by decide)) (Nat.le_refl _) (fits "vsub_1" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vsub_1") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep47.words scratch stem M 8192 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vsub_1"), 8192)] s next.val :=
    write_frame (KeyRotaryStep47.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep48.evaluate in
private theorem step48 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep48.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_17") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_17"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep48.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep48.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep48.safe scratch stem M 8192 s bounds
      (fits "vmm_2" 147456 (by decide)) (Nat.le_refl _) (fits "vmul_17" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_17") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep48.words scratch stem M 8192 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_17"), 8192)] s next.val :=
    write_frame (KeyRotaryStep48.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep49.evaluate in
private theorem step49 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep49.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_18") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vmul_18"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep49.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep49.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep49.safe scratch stem M 8192 s bounds
      (fits "vmm_2" 147456 (by decide)) (Nat.le_refl _) (fits "vmul_18" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_18") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep49.words scratch stem M 8192 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vmul_18"), 8192)] s next.val :=
    write_frame (KeyRotaryStep49.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep50.evaluate in
private theorem step50 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmul_17") 8192 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vmul_18") 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep50.code scratch stem 8192).surfaceBody s t ∧
      MemoryAs t (region scratch "vadd_5") 8192 (fun _ => bf plus16) ∧
      Frames [((region scratch "vadd_5"), 8192)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep50.evaluate scratch stem M 8192 s
  have ran : Trace (model M) bounds (KeyRotaryStep50.code scratch stem 8192).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep50.safe scratch stem M 8192 s bounds
      (fits "vmul_17" 8192 (by decide)) (fits "vmul_18" 8192 (by decide)) (Nat.le_refl _) (fits "vadd_5" 8192 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vadd_5") 8192 (fun _ => bf plus16) :=
    KeyRotaryStep50.words scratch stem M 8192 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vadd_5"), 8192)] s next.val :=
    write_frame (KeyRotaryStep50.frame scratch stem M 8192 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyRotaryStep51.evaluate in
private theorem step51 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vsub_1") 8192 (fun _ => bf plus16))
    (input1 : MemoryAs s (region scratch "vadd_5") 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyRotaryStep51.code scratch stem 16384).surfaceBody s t ∧
      MemoryAs t (region scratch "vcat_1") 16384 (fun _ => bf plus16) ∧
      Frames [((region scratch "vcat_1"), 16384)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyRotaryStep51.evaluate scratch stem M 16384 s
  have ran : Trace (model M) bounds (KeyRotaryStep51.code scratch stem 16384).surfaceBody s next.val :=
    ⟨next.property, KeyRotaryStep51.safe scratch stem M 16384 s bounds
      (fits "vsub_1" 8192 (by decide)) (fits "vadd_5" 8192 (by decide)) (Nat.le_refl _) (fits "vcat_1" 16384 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vcat_1") 16384 (fun _ => bf plus16) :=
    KeyRotaryStep51.words scratch stem M 16384 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vcat_1"), 16384)] s next.val :=
    write_frame (KeyRotaryStep51.frame scratch stem M 16384 s)
  exact ⟨next.val, ran, data, frame⟩


private def code (scratch : String) (stem : Nat → String) : List ComputeStmt :=
  ((KeyRotaryStep45.code scratch (stem 45) 8192).surfaceBody) ++
      ((KeyRotaryStep46.code scratch (stem 46) 8192).surfaceBody) ++
      ((KeyRotaryStep47.code scratch (stem 47) 8192).surfaceBody) ++
      ((KeyRotaryStep48.code scratch (stem 48) 8192).surfaceBody) ++
      ((KeyRotaryStep49.code scratch (stem 49) 8192).surfaceBody) ++
      ((KeyRotaryStep50.code scratch (stem 50) 8192).surfaceBody) ++
      ((KeyRotaryStep51.code scratch (stem 51) 16384).surfaceBody)

def writes (scratch : String) : List (RegionName × Nat) :=
  [((region scratch "vmul_15"), 8192), ((region scratch "vmul_16"), 8192), ((region scratch "vsub_1"), 8192), ((region scratch "vmul_17"), 8192), ((region scratch "vmul_18"), 8192), ((region scratch "vadd_5"), 8192), ((region scratch "vcat_1"), 16384)]

private theorem execute (scratch : String) (stem : Nat → String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (latent : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (code scratch stem) s t ∧
      MemoryAs t (region scratch "vcat_1") 16384 (fun _ => bf plus16) ∧ Frames (writes scratch) s t := by
  obtain ⟨s45, ran45, words45, frame45⟩ :=
    step45 scratch (stem 45) rest fits s latent
  obtain ⟨s46, ran46, words46, frame46⟩ :=
    step46 scratch (stem 46) rest fits s45 (keep frame45 (by simp [region]) latent)
  obtain ⟨s47, ran47, words47, frame47⟩ :=
    step47 scratch (stem 47) rest fits s46 (keep frame46 (by simp [region]) words45) words46
  obtain ⟨s48, ran48, words48, frame48⟩ :=
    step48 scratch (stem 48) rest fits s47 (keep (frame45.append (frame46.append frame47)) (by simp [region]) latent)
  obtain ⟨s49, ran49, words49, frame49⟩ :=
    step49 scratch (stem 49) rest fits s48 (keep (frame45.append (frame46.append (frame47.append frame48))) (by simp [region]) latent)
  obtain ⟨s50, ran50, words50, frame50⟩ :=
    step50 scratch (stem 50) rest fits s49 (keep frame49 (by simp [region]) words48) words49
  obtain ⟨s51, ran51, words51, frame51⟩ :=
    step51 scratch (stem 51) rest fits s50 (keep (frame48.append (frame49.append frame50)) (by simp [region]) words47) words50
  exact ⟨s51, (ran45.concat (ran46.concat (ran47.concat (ran48.concat (ran49.concat (ran50.concat ran51)))))), words51, (frame45.append (frame46.append (frame47.append (frame48.append (frame49.append (frame50.append frame51))))))⟩

private def originalStems : Nat → String
  | 45 => "r45"
  | 46 => "r46"
  | 47 => "r47"
  | 48 => "r48"
  | 49 => "r49"
  | 50 => "r50"
  | 51 => "r51"
  | _ => ""

private theorem original_source : code "" originalStems = (Kernels.original.surfaceBody.drop 238).take 35 := by
  unfold code originalStems
  rw [KeyRotaryStep45.original_source, KeyRotaryStep46.original_source, KeyRotaryStep47.original_source, KeyRotaryStep48.original_source, KeyRotaryStep49.original_source, KeyRotaryStep50.original_source, KeyRotaryStep51.original_source] <;> rfl

theorem original (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((Kernels.original.surfaceBody.drop 238).take 35) s t ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧ Frames (writes "") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "" originalStems rest original_fits s latent
  exact ⟨t, bind_trace ran original_source, data, frame⟩


private def candidateStems : Nat → String
  | 45 => "r42"
  | 46 => "r43"
  | 47 => "r44"
  | 48 => "r45"
  | 49 => "r46"
  | 50 => "r47"
  | 51 => "r48"
  | _ => ""

private theorem candidate_source : code "candidate_" candidateStems = (Kernels.candidate.surfaceBody.drop 221).take 35 := by
  unfold code candidateStems
  rw [KeyRotaryStep45.candidate_source, KeyRotaryStep46.candidate_source, KeyRotaryStep47.candidate_source, KeyRotaryStep48.candidate_source, KeyRotaryStep49.candidate_source, KeyRotaryStep50.candidate_source, KeyRotaryStep51.candidate_source] <;> rfl

theorem candidate (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((Kernels.candidate.surfaceBody.drop 221).take 35) s t ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧ Frames (writes "candidate_") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "candidate_" candidateStems rest candidate_fits s latent
  exact ⟨t, bind_trace ran candidate_source, data, frame⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyRotary
