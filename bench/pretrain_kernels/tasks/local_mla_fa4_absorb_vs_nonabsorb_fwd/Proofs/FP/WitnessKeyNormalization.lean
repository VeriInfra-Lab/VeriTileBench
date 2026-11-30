import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.NormalizationReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep29
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep30
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep31
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep32
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep33
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep34
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep35
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep36

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessKeyNormalization

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (bounds region write_frame keep bind_trace)
open NormalizationWords

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private def ports : List (String × Nat) :=
  [("vmm_2", 147456), ("vto_copy_4", 512), ("vto_copy_18", 131072), ("vpow_2", 131072), ("vmean_1", 256), ("vadd_3", 256), ("vrsqrt_1", 256), ("vmul_9", 131072), ("vmul_10", 131072), ("vto_copy_19", 131072)]

private def Fits (scratch : String) : Prop :=
  ∀ (name : String) (n : Nat), (name, n) ∈ ports → n ≤ bounds (region scratch name)

private theorem original_fits : Fits "" := by
  intro name n member
  have capacity : ports.all (fun p => decide (p.2 ≤ bounds (region "" p.1))) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp capacity (name,n) member)

private theorem candidate_fits : Fits "candidate_" := by
  intro name n member
  have capacity : ports.all (fun p => decide (p.2 ≤ bounds (region "candidate_" p.1))) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp capacity (name,n) member)


attribute [local irreducible] KeyNormalizationStep29.evaluate in
private theorem step29 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep29.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vto_copy_18") 131072 (fun _ => fp sixteen32) ∧
      Frames [((region scratch "vto_copy_18"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep29.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (KeyNormalizationStep29.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep29.safe scratch stem M 131072 s bounds
      (fits "vmm_2" 147456 (by decide)) (Nat.le_refl _) (fits "vto_copy_18" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vto_copy_18") 131072 (fun _ => fp sixteen32) :=
    KeyNormalizationStep29.words scratch stem M 131072 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vto_copy_18"), 131072)] s next.val :=
    write_frame (KeyNormalizationStep29.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep30.evaluate in
private theorem step30 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vto_copy_18") 131072 (fun _ => fp sixteen32)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep30.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vpow_2") 131072 (fun _ => fp square32) ∧
      Frames [((region scratch "vpow_2"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep30.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (KeyNormalizationStep30.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep30.safe scratch stem M 131072 s bounds
      (fits "vto_copy_18" 131072 (by decide)) (Nat.le_refl _) (fits "vpow_2" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vpow_2") 131072 (fun _ => fp square32) :=
    KeyNormalizationStep30.words scratch stem M 131072 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vpow_2"), 131072)] s next.val :=
    write_frame (KeyNormalizationStep30.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep31.evaluate in
private theorem step31 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vpow_2") 131072 (fun _ => fp square32)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep31.code scratch stem 256).surfaceBody s t ∧
      MemoryAs t (region scratch "vmean_1") 256 (fun _ => fp square32) ∧
      Frames [((region scratch "vmean_1"), 256)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep31.evaluate scratch stem M 256 s
  have ran : Trace (model M) bounds (KeyNormalizationStep31.code scratch stem 256).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep31.safe scratch stem M 256 s bounds
      (fits "vpow_2" 131072 (by decide)) (Nat.le_refl _) (fits "vmean_1" 256 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmean_1") 256 (fun _ => fp square32) :=
    KeyNormalizationStep31.words scratch stem M 256 s (Nat.le_refl _) (model_key_width rest _) input0
  have frame : Frames [((region scratch "vmean_1"), 256)] s next.val :=
    write_frame (KeyNormalizationStep31.frame scratch stem M 256 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep32.evaluate in
private theorem step32 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmean_1") 256 (fun _ => fp square32)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep32.code scratch stem 256).surfaceBody s t ∧
      MemoryAs t (region scratch "vadd_3") 256 (fun _ => fp square32) ∧
      Frames [((region scratch "vadd_3"), 256)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep32.evaluate scratch stem M 256 s
  have ran : Trace (model M) bounds (KeyNormalizationStep32.code scratch stem 256).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep32.safe scratch stem M 256 s bounds
      (fits "vmean_1" 256 (by decide)) (Nat.le_refl _) (fits "vadd_3" 256 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vadd_3") 256 (fun _ => fp square32) :=
    KeyNormalizationStep32.words scratch stem M 256 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vadd_3"), 256)] s next.val :=
    write_frame (KeyNormalizationStep32.frame scratch stem M 256 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep33.evaluate in
private theorem step33 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vadd_3") 256 (fun _ => fp square32)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep33.code scratch stem 256).surfaceBody s t ∧
      MemoryAs t (region scratch "vrsqrt_1") 256 (fun _ => fp inverse16) ∧
      Frames [((region scratch "vrsqrt_1"), 256)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep33.evaluate scratch stem M 256 s
  have ran : Trace (model M) bounds (KeyNormalizationStep33.code scratch stem 256).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep33.safe scratch stem M 256 s bounds
      (fits "vadd_3" 256 (by decide)) (Nat.le_refl _) (fits "vrsqrt_1" 256 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vrsqrt_1") 256 (fun _ => fp inverse16) :=
    KeyNormalizationStep33.words scratch stem M 256 s (Nat.le_refl _) input0
  have frame : Frames [((region scratch "vrsqrt_1"), 256)] s next.val :=
    write_frame (KeyNormalizationStep33.frame scratch stem M 256 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep34.evaluate in
private theorem step34 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vto_copy_18") 131072 (fun _ => fp sixteen32))
    (input1 : MemoryAs s (region scratch "vrsqrt_1") 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep34.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_9") 131072 (fun _ => fp one32) ∧
      Frames [((region scratch "vmul_9"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep34.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (KeyNormalizationStep34.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep34.safe scratch stem M 131072 s bounds
      (fits "vto_copy_18" 131072 (by decide)) (fits "vrsqrt_1" 256 (by decide)) (Nat.le_refl _) (fits "vmul_9" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_9") 131072 (fun _ => fp one32) :=
    KeyNormalizationStep34.words scratch stem M 131072 s (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vmul_9"), 131072)] s next.val :=
    write_frame (KeyNormalizationStep34.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep35.evaluate in
private theorem step35 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf queryWord))
    (input1 : MemoryAs s (region scratch "vmul_9") 131072 (fun _ => fp one32)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep35.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vmul_10") 131072 (fun _ => fp (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord) one32)) ∧
      Frames [((region scratch "vmul_10"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep35.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (KeyNormalizationStep35.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep35.safe scratch stem M 131072 s bounds
      (fits "vto_copy_4" 512 (by decide)) (fits "vmul_9" 131072 (by decide)) (Nat.le_refl _) (fits "vmul_10" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vmul_10") 131072 (fun _ => fp (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord) one32)) :=
    NormalizationReadback.scale_key scratch stem M 131072 s queryWord (Nat.le_refl _) input0 input1
  have frame : Frames [((region scratch "vmul_10"), 131072)] s next.val :=
    write_frame (KeyNormalizationStep35.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


attribute [local irreducible] KeyNormalizationStep36.evaluate in
private theorem step36 (scratch stem : String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (input0 : MemoryAs s (region scratch "vmul_10") 131072 (fun _ => fp (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord) one32))) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (KeyNormalizationStep36.code scratch stem 131072).surfaceBody s t ∧
      MemoryAs t (region scratch "vto_copy_19") 131072 (fun _ => bf queryWord) ∧
      Frames [((region scratch "vto_copy_19"), 131072)] s t := by
  let M := witnessRest (withKeyWidth rest)
  let next := KeyNormalizationStep36.evaluate scratch stem M 131072 s
  have ran : Trace (model M) bounds (KeyNormalizationStep36.code scratch stem 131072).surfaceBody s next.val :=
    ⟨next.property, KeyNormalizationStep36.safe scratch stem M 131072 s bounds
      (fits "vmul_10" 131072 (by decide)) (Nat.le_refl _) (fits "vto_copy_19" 131072 (by decide))⟩
  have data : MemoryAs next.val (region scratch "vto_copy_19") 131072 (fun _ => bf queryWord) :=
    fun i live => (NormalizationReadback.cast_key scratch stem M 131072 s _ (Nat.le_refl _) input0 i live).trans
      (congrArg bf NormalizationReadback.witness_gain)
  have frame : Frames [((region scratch "vto_copy_19"), 131072)] s next.val :=
    write_frame (KeyNormalizationStep36.frame scratch stem M 131072 s)
  exact ⟨next.val, ran, data, frame⟩


private def code (scratch : String) (stem : Nat → String) : List ComputeStmt :=
  ((KeyNormalizationStep29.code scratch (stem 29) 131072).surfaceBody) ++
      ((KeyNormalizationStep30.code scratch (stem 30) 131072).surfaceBody) ++
      ((KeyNormalizationStep31.code scratch (stem 31) 256).surfaceBody) ++
      ((KeyNormalizationStep32.code scratch (stem 32) 256).surfaceBody) ++
      ((KeyNormalizationStep33.code scratch (stem 33) 256).surfaceBody) ++
      ((KeyNormalizationStep34.code scratch (stem 34) 131072).surfaceBody) ++
      ((KeyNormalizationStep35.code scratch (stem 35) 131072).surfaceBody) ++
      ((KeyNormalizationStep36.code scratch (stem 36) 131072).surfaceBody)

def writes (scratch : String) : List (RegionName × Nat) :=
  [((region scratch "vto_copy_18"), 131072), ((region scratch "vpow_2"), 131072), ((region scratch "vmean_1"), 256), ((region scratch "vadd_3"), 256), ((region scratch "vrsqrt_1"), 256), ((region scratch "vmul_9"), 131072), ((region scratch "vmul_10"), 131072), ((region scratch "vto_copy_19"), 131072)]

private theorem execute (scratch : String) (stem : Nat → String) (rest : Algebra Word) (fits : Fits scratch)
    (s : State Word)
    (latent : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (gain : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf queryWord)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (code scratch stem) s t ∧
      MemoryAs t (region scratch "vto_copy_19") 131072 (fun _ => bf queryWord) ∧ Frames (writes scratch) s t := by
  obtain ⟨s29, ran29, words29, frame29⟩ :=
    step29 scratch (stem 29) rest fits s latent
  obtain ⟨s30, ran30, words30, frame30⟩ :=
    step30 scratch (stem 30) rest fits s29 words29
  obtain ⟨s31, ran31, words31, frame31⟩ :=
    step31 scratch (stem 31) rest fits s30 words30
  obtain ⟨s32, ran32, words32, frame32⟩ :=
    step32 scratch (stem 32) rest fits s31 words31
  obtain ⟨s33, ran33, words33, frame33⟩ :=
    step33 scratch (stem 33) rest fits s32 words32
  obtain ⟨s34, ran34, words34, frame34⟩ :=
    step34 scratch (stem 34) rest fits s33 (keep (frame30.append (frame31.append (frame32.append frame33))) (by simp [region]) words29) words33
  obtain ⟨s35, ran35, words35, frame35⟩ :=
    step35 scratch (stem 35) rest fits s34 (keep (frame29.append (frame30.append (frame31.append (frame32.append (frame33.append frame34))))) (by simp [region]) gain) words34
  obtain ⟨s36, ran36, words36, frame36⟩ :=
    step36 scratch (stem 36) rest fits s35 words35
  exact ⟨s36, (ran29.concat (ran30.concat (ran31.concat (ran32.concat (ran33.concat (ran34.concat (ran35.concat ran36))))))), words36, (frame29.append (frame30.append (frame31.append (frame32.append (frame33.append (frame34.append (frame35.append frame36)))))))⟩

private def originalStems : Nat → String
  | 29 => "r29"
  | 30 => "r30"
  | 31 => "r31"
  | 32 => "r32"
  | 33 => "r33"
  | 34 => "r34"
  | 35 => "r35"
  | 36 => "r36"
  | _ => ""

private theorem original_source : code "" originalStems = (local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 154).take 41 := by
  unfold code originalStems
  rw [KeyNormalizationStep29.original_source, KeyNormalizationStep30.original_source, KeyNormalizationStep31.original_source, KeyNormalizationStep32.original_source, KeyNormalizationStep33.original_source, KeyNormalizationStep34.original_source, KeyNormalizationStep35.original_source, KeyNormalizationStep36.original_source]
  rfl

theorem original (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (gain : MemoryAs s "vto_copy_4" 512 (fun _ => bf queryWord)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 154).take 41) s t ∧
      MemoryAs t "vto_copy_19" 131072 (fun _ => bf queryWord) ∧ Frames (writes "") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "" originalStems rest original_fits s latent gain
  exact ⟨t, bind_trace ran original_source, data, frame⟩


private def candidateStems : Nat → String
  | 29 => "r27"
  | 30 => "r28"
  | 31 => "r29"
  | 32 => "r30"
  | 33 => "r31"
  | 34 => "r32"
  | 35 => "r33"
  | 36 => "r34"
  | _ => ""

private theorem candidate_source : code "candidate_" candidateStems = (local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 145).take 41 := by
  unfold code candidateStems
  rw [KeyNormalizationStep29.candidate_source, KeyNormalizationStep30.candidate_source, KeyNormalizationStep31.candidate_source, KeyNormalizationStep32.candidate_source, KeyNormalizationStep33.candidate_source, KeyNormalizationStep34.candidate_source, KeyNormalizationStep35.candidate_source, KeyNormalizationStep36.candidate_source]
  rfl

theorem candidate (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (gain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf queryWord)) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 145).take 41) s t ∧
      MemoryAs t "candidate_vto_copy_19" 131072 (fun _ => bf queryWord) ∧ Frames (writes "candidate_") s t := by
  obtain ⟨t, ran, data, frame⟩ := execute "candidate_" candidateStems rest candidate_fits s latent gain
  exact ⟨t, bind_trace ran candidate_source, data, frame⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessKeyNormalization
