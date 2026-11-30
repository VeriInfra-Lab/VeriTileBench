import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original0Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original1Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original2Words
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep04
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep05
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep06
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ProjectionStep07
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original9Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original10Words
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep12
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep13
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ProjectionStep14

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model witnessRest
  projectionScale inverse16 sixteen16 one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 26000000
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (write_frame keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyGammaParameter keyLatent keyWeight)
open VeriTile.Triton.FP.HD256NonAbsorbScore (queryProjection queryHeads tokens projectionRest projectionModel)

open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds queryProjection queryHeads tokens
private abbrev bounds := WitnessInput.bounds

structure Inputs (s : State Word) : Prop where
  wq : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  gq : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  projQ : MemoryAs s "parameter2" 524288 (fun i => fp (queryHeads i))
  wk : MemoryAs s "parameter3" 294912 (fun i => fp (WitnessInput.keyProjection i))
  gk : MemoryAs s "parameter4" 512 (fun _ => fp keyGammaParameter)
  projK : MemoryAs s "parameter5" 1835008 (fun i => fp (WitnessInput.keyHeads i))
  wo : MemoryAs s "parameter6" 1048576 (fun _ => fp zero32)
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))

structure Prepared (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "vto_copy_3" 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "vto_copy_5" 1835008 (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)

attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runOriginal0 in
private theorem stage0_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 131072)
    (reads : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (widthOriginal0 width).surfaceBody s t ∧
      MemoryAs t "vmul" width (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧ Frames [("vmul",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := runOriginal0 M width s
  have ran : Trace (model M) bounds (widthOriginal0 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal0 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul" width (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    stageWordsOriginal0 M width s inside reads
  have saved : Frames [("vmul",width)] s next.val :=
    write_frame (frameOriginal0 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage0_code : (widthOriginal0 131072).surfaceBody = ((Kernels.original.surfaceBody.drop 0).take 5) :=
  (congrArg ComputeKernel.surfaceBody widthOriginal0_exact).trans (by rfl)

attribute [local irreducible] runOriginal1 in
private theorem stage1_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 256)
    (reads : MemoryAs s "parameter1" 256 (fun _ => fp zero32)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (widthOriginal1 width).surfaceBody s t ∧
      MemoryAs t "vmul_1" width (fun _ => fp zero32) ∧ Frames [("vmul_1",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := runOriginal1 M width s
  have ran : Trace (model M) bounds (widthOriginal1 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal1 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_1" width (fun _ => fp zero32) :=
    stageWordsOriginal1 M width s inside reads
  have saved : Frames [("vmul_1",width)] s next.val :=
    write_frame (frameOriginal1 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage1_code : (widthOriginal1 256).surfaceBody = ((Kernels.original.surfaceBody.drop 5).take 5) :=
  (congrArg ComputeKernel.surfaceBody widthOriginal1_exact).trans (by rfl)

attribute [local irreducible] runOriginal2 in
private theorem stage2_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 256)
    (reads : MemoryAs s "vmul_1" 256 (fun _ => fp zero32)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (widthOriginal2 width).surfaceBody s t ∧
      MemoryAs t "vadd" width (fun _ => fp one32) ∧ Frames [("vadd",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := runOriginal2 M width s
  have ran : Trace (model M) bounds (widthOriginal2 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal2 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vadd" width (fun _ => fp one32) :=
    stageWordsOriginal2 M width s inside reads
  have saved : Frames [("vadd",width)] s next.val :=
    write_frame (frameOriginal2 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage2_code : (widthOriginal2 256).surfaceBody = ((Kernels.original.surfaceBody.drop 10).take 5) :=
  (congrArg ComputeKernel.surfaceBody widthOriginal2_exact).trans (by rfl)

attribute [local irreducible] VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal3 in
private theorem stage3_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 524288)
    (reads : MemoryAs s "parameter2" 524288 (fun i => fp (queryHeads i))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal3 width).surfaceBody s t ∧
      MemoryAs t "vmul_2" width (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧ Frames [("vmul_2",width)] s t := by
  let M := witnessRest rest
  let next := VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal3 M width s
  have ran : Trace (projectionModel M) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal3 width).surfaceBody s next.val :=
    ⟨next.property, VeriTile.Triton.FP.HD256NonAbsorbScore.safeOriginal3 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_2" width (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.stageWordsOriginal3 M width s inside reads
  have saved : Frames [("vmul_2",width)] s next.val :=
    write_frame (VeriTile.Triton.FP.HD256NonAbsorbScore.frameOriginal3 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage3_code : (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal3 524288).surfaceBody = ((Kernels.original.surfaceBody.drop 15).take 5) :=
  (congrArg ComputeKernel.surfaceBody VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal3_exact).trans (by rfl)

attribute [local irreducible] ProjectionStep04.evaluate in
private theorem stage4_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 294912)
    (reads : MemoryAs s "parameter3" 294912 (fun i => fp (WitnessInput.keyProjection i))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep04.code "" width).surfaceBody s t ∧
      MemoryAs t "vmul_3" width (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyProjection i) projectionScale)) ∧ Frames [("vmul_3",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep04.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep04.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep04.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_3" width (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyProjection i) projectionScale)) :=
    ProjectionStep04.words "" M width s inside reads
  have saved : Frames [("vmul_3",width)] s next.val :=
    write_frame (ProjectionStep04.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage4_code : (ProjectionStep04.code "" 294912).surfaceBody = ((Kernels.original.surfaceBody.drop 20).take 5) :=
  ProjectionStep04.original_source

attribute [local irreducible] ProjectionStep05.evaluate in
private theorem stage5_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 512)
    (reads : MemoryAs s "parameter4" 512 (fun _ => fp keyGammaParameter)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep05.code "" width).surfaceBody s t ∧
      MemoryAs t "vmul_4" width (fun _ => fp ScoreWitness.scaledGamma) ∧ Frames [("vmul_4",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep05.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep05.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep05.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_4" width (fun _ => fp ScoreWitness.scaledGamma) :=
    ProjectionStep05.words "" M width s inside reads
  have saved : Frames [("vmul_4",width)] s next.val :=
    write_frame (ProjectionStep05.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage5_code : (ProjectionStep05.code "" 512).surfaceBody = ((Kernels.original.surfaceBody.drop 25).take 5) :=
  ProjectionStep05.original_source

attribute [local irreducible] ProjectionStep06.evaluate in
private theorem stage6_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 512)
    (reads : MemoryAs s "vmul_4" 512 (fun _ => fp ScoreWitness.scaledGamma)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep06.code "" width).surfaceBody s t ∧
      MemoryAs t "vadd_1" width (fun _ => fp ScoreWitness.addedGamma) ∧ Frames [("vadd_1",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep06.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep06.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep06.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vadd_1" width (fun _ => fp ScoreWitness.addedGamma) :=
    ProjectionStep06.words "" M width s inside reads
  have saved : Frames [("vadd_1",width)] s next.val :=
    write_frame (ProjectionStep06.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage6_code : (ProjectionStep06.code "" 512).surfaceBody = ((Kernels.original.surfaceBody.drop 30).take 5) :=
  ProjectionStep06.original_source

attribute [local irreducible] ProjectionStep07.evaluate in
private theorem stage7_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 1835008)
    (reads : MemoryAs s "parameter5" 1835008 (fun i => fp (WitnessInput.keyHeads i))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep07.code "" width).surfaceBody s t ∧
      MemoryAs t "vmul_5" width (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale)) ∧ Frames [("vmul_5",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep07.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep07.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep07.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_5" width (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale)) :=
    ProjectionStep07.words "" M width s inside reads
  have saved : Frames [("vmul_5",width)] s next.val :=
    write_frame (ProjectionStep07.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage7_code : (ProjectionStep07.code "" 1835008).surfaceBody = ((Kernels.original.surfaceBody.drop 35).take 5) :=
  ProjectionStep07.original_source

attribute [local irreducible] VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal8 in
private theorem stage8_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 1048576)
    (reads : MemoryAs s "parameter6" 1048576 (fun _ => fp zero32)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal8 width).surfaceBody s t ∧
      MemoryAs t "vmul_6" width (fun _ => fp zero32) ∧ Frames [("vmul_6",width)] s t := by
  let M := witnessRest rest
  let next := VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal8 M width s
  have ran : Trace (projectionModel M) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal8 width).surfaceBody s next.val :=
    ⟨next.property, VeriTile.Triton.FP.HD256NonAbsorbScore.safeOriginal8 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vmul_6" width (fun _ => fp zero32) :=
    fun i live => VeriTile.Triton.FP.HD256NonAbsorbScore.zero_projectionOriginal M width s inside reads i live
  have saved : Frames [("vmul_6",width)] s next.val :=
    write_frame (VeriTile.Triton.FP.HD256NonAbsorbScore.frameOriginal8 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage8_code : (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal8 1048576).surfaceBody = ((Kernels.original.surfaceBody.drop 40).take 5) :=
  (congrArg ComputeKernel.surfaceBody VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal8_exact).trans (by rfl)

attribute [local irreducible] runOriginal9 in
private theorem stage9_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 131072)
    (reads : MemoryAs s "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (widthOriginal9 width).surfaceBody s t ∧
      MemoryAs t "vto_copy" width (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)) ∧ Frames [("vto_copy",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := runOriginal9 M width s
  have ran : Trace (model M) bounds (widthOriginal9 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal9 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy" width (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)) :=
    stageWordsOriginal9 M width s inside reads
  have saved : Frames [("vto_copy",width)] s next.val :=
    write_frame (frameOriginal9 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage9_code : (widthOriginal9 131072).surfaceBody = ((Kernels.original.surfaceBody.drop 45).take 5) :=
  (congrArg ComputeKernel.surfaceBody widthOriginal9_exact).trans (by rfl)

attribute [local irreducible] runOriginal10 in
private theorem stage10_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 256)
    (reads : MemoryAs s "vadd" 256 (fun _ => fp one32)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (widthOriginal10 width).surfaceBody s t ∧
      MemoryAs t "vto_copy_1" width (fun _ => bf one16) ∧ Frames [("vto_copy_1",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := runOriginal10 M width s
  have ran : Trace (model M) bounds (widthOriginal10 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal10 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_1" width (fun _ => bf one16) :=
    stageWordsOriginal10 M width s inside reads
  have saved : Frames [("vto_copy_1",width)] s next.val :=
    write_frame (frameOriginal10 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage10_code : (widthOriginal10 256).surfaceBody = ((Kernels.original.surfaceBody.drop 50).take 5) :=
  (congrArg ComputeKernel.surfaceBody widthOriginal10_exact).trans (by rfl)

attribute [local irreducible] VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal11 in
private theorem stage11_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 524288)
    (reads : MemoryAs s "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal11 width).surfaceBody s t ∧
      MemoryAs t "vto_copy_2" width (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16)) ∧ Frames [("vto_copy_2",width)] s t := by
  let M := witnessRest rest
  let next := VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal11 M width s
  have ran : Trace (projectionModel M) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal11 width).surfaceBody s next.val :=
    ⟨next.property, VeriTile.Triton.FP.HD256NonAbsorbScore.safeOriginal11 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_2" width (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16)) :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.stageWordsOriginal11 M width s inside reads
  have saved : Frames [("vto_copy_2",width)] s next.val :=
    write_frame (VeriTile.Triton.FP.HD256NonAbsorbScore.frameOriginal11 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage11_code : (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal11 524288).surfaceBody = ((Kernels.original.surfaceBody.drop 55).take 5) :=
  (congrArg ComputeKernel.surfaceBody VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal11_exact).trans (by rfl)

attribute [local irreducible] ProjectionStep12.evaluate in
private theorem stage12_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 294912)
    (reads : MemoryAs s "vmul_3" 294912 (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyProjection i) projectionScale))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep12.code "" width).surfaceBody s t ∧
      MemoryAs t "vto_copy_3" width (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16)) ∧ Frames [("vto_copy_3",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep12.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep12.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep12.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_3" width (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16)) :=
    ProjectionStep12.words "" M width s inside reads
  have saved : Frames [("vto_copy_3",width)] s next.val :=
    write_frame (ProjectionStep12.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage12_code : (ProjectionStep12.code "" 294912).surfaceBody = ((Kernels.original.surfaceBody.drop 60).take 5) :=
  ProjectionStep12.original_source

attribute [local irreducible] ProjectionStep13.evaluate in
private theorem stage13_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 512)
    (reads : MemoryAs s "vadd_1" 512 (fun _ => fp ScoreWitness.addedGamma)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep13.code "" width).surfaceBody s t ∧
      MemoryAs t "vto_copy_4" width (fun _ => bf keyLatent) ∧ Frames [("vto_copy_4",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep13.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep13.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep13.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_4" width (fun _ => bf keyLatent) :=
    ProjectionStep13.words "" M width s inside reads
  have saved : Frames [("vto_copy_4",width)] s next.val :=
    write_frame (ProjectionStep13.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage13_code : (ProjectionStep13.code "" 512).surfaceBody = ((Kernels.original.surfaceBody.drop 65).take 5) :=
  ProjectionStep13.original_source

attribute [local irreducible] ProjectionStep14.evaluate in
private theorem stage14_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 1835008)
    (reads : MemoryAs s "vmul_5" 1835008 (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale))) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (ProjectionStep14.code "" width).surfaceBody s t ∧
      MemoryAs t "vto_copy_5" width (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16)) ∧ Frames [("vto_copy_5",width)] s t := by
  let M := projectionRest (witnessRest rest)
  let next := ProjectionStep14.evaluate "" M width s
  have ran : Trace (model M) bounds (ProjectionStep14.code "" width).surfaceBody s next.val :=
    ⟨next.property, ProjectionStep14.safe "" M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_5" width (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16)) :=
    ProjectionStep14.words "" M width s inside reads
  have saved : Frames [("vto_copy_5",width)] s next.val :=
    write_frame (ProjectionStep14.frame "" M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage14_code : (ProjectionStep14.code "" 1835008).surfaceBody = ((Kernels.original.surfaceBody.drop 70).take 5) :=
  ProjectionStep14.original_source

attribute [local irreducible] VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal15 in
private theorem stage15_at (rest : Algebra Word) (s : State Word) (width : Nat) (inside : width ≤ 1048576)
    (reads : MemoryAs s "vmul_6" 1048576 (fun _ => fp zero32)) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal15 width).surfaceBody s t ∧
      MemoryAs t "vto_copy_6" width (fun _ => bf plus16) ∧ Frames [("vto_copy_6",width)] s t := by
  let M := witnessRest rest
  let next := VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal15 M width s
  have ran : Trace (projectionModel M) bounds (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal15 width).surfaceBody s next.val :=
    ⟨next.property, VeriTile.Triton.FP.HD256NonAbsorbScore.safeOriginal15 M width s bounds
      (by decide +kernel) inside (inside.trans (by decide +kernel))⟩
  have data : MemoryAs next.val "vto_copy_6" width (fun _ => bf plus16) :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.stageWordsOriginal15 M width s inside reads
  have saved : Frames [("vto_copy_6",width)] s next.val :=
    write_frame (VeriTile.Triton.FP.HD256NonAbsorbScore.frameOriginal15 M width s)
  exact ⟨next.val,ran,data,saved⟩

private theorem stage15_code : (VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal15 1048576).surfaceBody = ((Kernels.original.surfaceBody.drop 75).take 5) :=
  (congrArg ComputeKernel.surfaceBody VeriTile.Triton.FP.HD256NonAbsorbScore.widthOriginal15_exact).trans (by rfl)

private theorem source_layout :
      (((Kernels.original.surfaceBody.drop 0).take 5) ++ (((Kernels.original.surfaceBody.drop 5).take 5) ++ (((Kernels.original.surfaceBody.drop 10).take 5) ++ (((Kernels.original.surfaceBody.drop 15).take 5) ++ (((Kernels.original.surfaceBody.drop 20).take 5) ++ (((Kernels.original.surfaceBody.drop 25).take 5) ++ (((Kernels.original.surfaceBody.drop 30).take 5) ++ (((Kernels.original.surfaceBody.drop 35).take 5) ++ (((Kernels.original.surfaceBody.drop 40).take 5) ++ (((Kernels.original.surfaceBody.drop 45).take 5) ++ (((Kernels.original.surfaceBody.drop 50).take 5) ++ (((Kernels.original.surfaceBody.drop 55).take 5) ++ (((Kernels.original.surfaceBody.drop 60).take 5) ++ (((Kernels.original.surfaceBody.drop 65).take 5) ++ (((Kernels.original.surfaceBody.drop 70).take 5) ++ ((Kernels.original.surfaceBody.drop 75).take 5)))))))))))))))) =
      Kernels.original.surfaceBody.take 80 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (projectionRest (witnessRest rest))) bounds (Kernels.original.surfaceBody.take 80) s t ∧
      Prepared t := by
  obtain ⟨s0,ran0,words0,frame0⟩ :=
    stage0_at rest s 131072 (Nat.le_refl _) incoming.wq
  obtain ⟨s1,ran1,words1,frame1⟩ :=
    stage1_at rest s0 256 (Nat.le_refl _) (keep frame0 (by decide) incoming.gq)
  obtain ⟨s2,ran2,words2,frame2⟩ :=
    stage2_at rest s1 256 (Nat.le_refl _) words1
  obtain ⟨s3,ran3,words3,frame3⟩ :=
    stage3_at rest s2 524288 (Nat.le_refl _) (keep (frame0.append (frame1.append frame2)) (by decide) incoming.projQ)
  obtain ⟨s4,ran4,words4,frame4⟩ :=
    stage4_at rest s3 294912 (Nat.le_refl _) (keep (frame0.append (frame1.append (frame2.append frame3))) (by decide) incoming.wk)
  obtain ⟨s5,ran5,words5,frame5⟩ :=
    stage5_at rest s4 512 (Nat.le_refl _) (keep (frame0.append (frame1.append (frame2.append (frame3.append frame4)))) (by decide) incoming.gk)
  obtain ⟨s6,ran6,words6,frame6⟩ :=
    stage6_at rest s5 512 (Nat.le_refl _) words5
  obtain ⟨s7,ran7,words7,frame7⟩ :=
    stage7_at rest s6 1835008 (Nat.le_refl _) (keep (frame0.append (frame1.append (frame2.append (frame3.append (frame4.append (frame5.append frame6)))))) (by decide) incoming.projK)
  obtain ⟨s8,ran8,words8,frame8⟩ :=
    stage8_at rest s7 1048576 (Nat.le_refl _) (keep (frame0.append (frame1.append (frame2.append (frame3.append (frame4.append (frame5.append (frame6.append frame7))))))) (by decide) incoming.wo)
  obtain ⟨s9,ran9,words9,frame9⟩ :=
    stage9_at rest s8 131072 (Nat.le_refl _) (keep (frame1.append (frame2.append (frame3.append (frame4.append (frame5.append (frame6.append (frame7.append frame8))))))) (by decide) words0)
  obtain ⟨s10,ran10,words10,frame10⟩ :=
    stage10_at rest s9 256 (Nat.le_refl _) (keep (frame3.append (frame4.append (frame5.append (frame6.append (frame7.append (frame8.append frame9)))))) (by decide) words2)
  obtain ⟨s11,ran11,words11,frame11⟩ :=
    stage11_at rest s10 524288 (Nat.le_refl _) (keep (frame4.append (frame5.append (frame6.append (frame7.append (frame8.append (frame9.append frame10)))))) (by decide) words3)
  obtain ⟨s12,ran12,words12,frame12⟩ :=
    stage12_at rest s11 294912 (Nat.le_refl _) (keep (frame5.append (frame6.append (frame7.append (frame8.append (frame9.append (frame10.append frame11)))))) (by decide) words4)
  obtain ⟨s13,ran13,words13,frame13⟩ :=
    stage13_at rest s12 512 (Nat.le_refl _) (keep (frame7.append (frame8.append (frame9.append (frame10.append (frame11.append frame12))))) (by decide) words6)
  obtain ⟨s14,ran14,words14,frame14⟩ :=
    stage14_at rest s13 1835008 (Nat.le_refl _) (keep (frame8.append (frame9.append (frame10.append (frame11.append (frame12.append frame13))))) (by decide) words7)
  obtain ⟨s15,ran15,words15,frame15⟩ :=
    stage15_at rest s14 1048576 (Nat.le_refl _) (keep (frame9.append (frame10.append (frame11.append (frame12.append (frame13.append frame14))))) (by decide) words8)
  refine ⟨s15,pin ((pin ran0 stage0_code).concat ((pin ran1 stage1_code).concat ((pin ran2 stage2_code).concat ((pin ran3 stage3_code).concat ((pin ran4 stage4_code).concat ((pin ran5 stage5_code).concat ((pin ran6 stage6_code).concat ((pin ran7 stage7_code).concat ((pin ran8 stage8_code).concat ((pin ran9 stage9_code).concat ((pin ran10 stage10_code).concat ((pin ran11 stage11_code).concat ((pin ran12 stage12_code).concat ((pin ran13 stage13_code).concat ((pin ran14 stage14_code).concat (pin ran15 stage15_code)))))))))))))))) source_layout, ?_⟩
  constructor
  · exact keep (frame0.append (frame1.append (frame2.append (frame3.append (frame4.append (frame5.append (frame6.append (frame7.append (frame8.append (frame9.append (frame10.append (frame11.append (frame12.append (frame13.append (frame14.append frame15))))))))))))))) (by decide) incoming.tokens
  · exact keep (frame10.append (frame11.append (frame12.append (frame13.append (frame14.append frame15))))) (by decide) words9
  · exact keep (frame11.append (frame12.append (frame13.append (frame14.append frame15)))) (by decide) words10
  · exact keep (frame12.append (frame13.append (frame14.append frame15))) (by decide) words11
  · exact keep (frame13.append (frame14.append frame15)) (by decide) words12
  · exact keep (frame14.append frame15) (by decide) words13
  · exact keep frame15 (by decide) words14
  · exact words15

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix
