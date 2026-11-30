import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original29Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original30Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original31Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original32Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original33Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original34Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original35Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original36Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original37MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def original_chunk3_ports : List (RegionName × Nat) :=
  [("input0", 131072), ("vadd_3", 256), ("vmean_1", 256), ("vmm_2", 81920),
   ("vmm_3", 524288), ("vmul_10", 65536), ("vmul_9", 65536), ("vpow_2", 65536),
   ("vrsqrt_1", 256), ("vto_copy_18", 65536), ("vto_copy_19", 65536), ("vto_copy_3", 163840),
   ("vto_copy_4", 256), ("vto_copy_5", 524288)]

def original_chunk3_writes : List RegionName :=
  ["vmm_2", "vto_copy_18", "vpow_2", "vmean_1", "vadd_3", "vrsqrt_1", "vmul_9", "vmul_10", "vto_copy_19", "vmm_3"]

theorem original_chunk3_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk3_ports → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original28.surfaceBody ++
      original29.surfaceBody ++
      original30.surfaceBody ++
      original31.surfaceBody ++
      original32.surfaceBody ++
      original33.surfaceBody ++
      original34.surfaceBody ++
      original35.surfaceBody ++
      original36.surfaceBody ++
      original37.surfaceBody) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk3_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s28, trace28, frame28, words28⟩ := executeWordsOriginal28 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_vto_copy_3) (fit "input0" 131072 (by decide)) (fit "vto_copy_3" 163840 (by decide)) (fit "vmm_2" 81920 (by decide))
  have keep_vmasked_fill_28 : MemoryAs s28 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame28 (by decide) mem_vmasked_fill
  have keep_vmm_1_28 : MemoryAs s28 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame28 (by decide) mem_vmm_1
  have keep_vto_copy_4_28 : MemoryAs s28 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame28 (by decide) mem_vto_copy_4
  have keep_vto_copy_5_28 : MemoryAs s28 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame28 (by decide) mem_vto_copy_5
  have keep_vto_copy_6_28 : MemoryAs s28 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame28 (by decide) mem_vto_copy_6
  let pack29 := runOriginal29 primitive 65536 s28
  let s29 := pack29.val
  have trace29 : Trace (model primitive) b original29.surfaceBody s28 s29 := by
    rw [←widthOriginal29_exact]
    exact ⟨pack29.property, safeOriginal29 primitive 65536 s28 b (fit "vmm_2" 81920 (by decide)) (by decide) (fit "vto_copy_18" 65536 (by decide))⟩
  have frame29 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_18" ∨ 65536≤off → s29.mem x off=s28.mem x off :=
    frameOriginal29 primitive 65536 s28
  have words29 : MemoryAs s29 "vto_copy_18" 65536 (fun _ => fp sixteen32) := stageWordsOriginal29 primitive 65536 s28 (by decide) words28
  have keep_vmasked_fill_29 : MemoryAs s29 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame29 (by decide) keep_vmasked_fill_28
  have keep_vmm_1_29 : MemoryAs s29 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame29 (by decide) keep_vmm_1_28
  have keep_vto_copy_4_29 : MemoryAs s29 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame29 (by decide) keep_vto_copy_4_28
  have keep_vto_copy_5_29 : MemoryAs s29 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame29 (by decide) keep_vto_copy_5_28
  have keep_vto_copy_6_29 : MemoryAs s29 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame29 (by decide) keep_vto_copy_6_28
  have keep_vmm_2_29 : MemoryAs s29 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame29 (by decide) words28
  let pack30 := runOriginal30 primitive 65536 s29
  let s30 := pack30.val
  have trace30 : Trace (model primitive) b original30.surfaceBody s29 s30 := by
    rw [←widthOriginal30_exact]
    exact ⟨pack30.property, safeOriginal30 primitive 65536 s29 b (fit "vto_copy_18" 65536 (by decide)) (by decide) (fit "vpow_2" 65536 (by decide))⟩
  have frame30 : ∀ (x : RegionName) (off : Nat), x≠"vpow_2" ∨ 65536≤off → s30.mem x off=s29.mem x off :=
    frameOriginal30 primitive 65536 s29
  have words30 : MemoryAs s30 "vpow_2" 65536 (fun _ => fp square32) := stageWordsOriginal30 primitive 65536 s29 (by decide) words29
  have keep_vmasked_fill_30 : MemoryAs s30 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame30 (by decide) keep_vmasked_fill_29
  have keep_vmm_1_30 : MemoryAs s30 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame30 (by decide) keep_vmm_1_29
  have keep_vto_copy_4_30 : MemoryAs s30 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame30 (by decide) keep_vto_copy_4_29
  have keep_vto_copy_5_30 : MemoryAs s30 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame30 (by decide) keep_vto_copy_5_29
  have keep_vto_copy_6_30 : MemoryAs s30 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame30 (by decide) keep_vto_copy_6_29
  have keep_vmm_2_30 : MemoryAs s30 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame30 (by decide) keep_vmm_2_29
  have keep_vto_copy_18_30 : MemoryAs s30 "vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame30 (by decide) words29
  let pack31 := runOriginal31 primitive 256 s30
  let s31 := pack31.val
  have trace31 : Trace (model primitive) b original31.surfaceBody s30 s31 := by
    rw [←widthOriginal31_exact]
    exact ⟨pack31.property, safeOriginal31 primitive 256 s30 b (fit "vpow_2" 65536 (by decide)) (by decide) (fit "vmean_1" 256 (by decide))⟩
  have frame31 : ∀ (x : RegionName) (off : Nat), x≠"vmean_1" ∨ 256≤off → s31.mem x off=s30.mem x off :=
    frameOriginal31 primitive 256 s30
  have words31 : MemoryAs s31 "vmean_1" 256 (fun _ => fp square32) := stageWordsOriginal31 primitive 256 s30 (by decide) words30
  have keep_vmasked_fill_31 : MemoryAs s31 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame31 (by decide) keep_vmasked_fill_30
  have keep_vmm_1_31 : MemoryAs s31 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame31 (by decide) keep_vmm_1_30
  have keep_vto_copy_4_31 : MemoryAs s31 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame31 (by decide) keep_vto_copy_4_30
  have keep_vto_copy_5_31 : MemoryAs s31 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame31 (by decide) keep_vto_copy_5_30
  have keep_vto_copy_6_31 : MemoryAs s31 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame31 (by decide) keep_vto_copy_6_30
  have keep_vmm_2_31 : MemoryAs s31 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame31 (by decide) keep_vmm_2_30
  have keep_vto_copy_18_31 : MemoryAs s31 "vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame31 (by decide) keep_vto_copy_18_30
  let pack32 := runOriginal32 primitive 256 s31
  let s32 := pack32.val
  have trace32 : Trace (model primitive) b original32.surfaceBody s31 s32 := by
    rw [←widthOriginal32_exact]
    exact ⟨pack32.property, safeOriginal32 primitive 256 s31 b (fit "vmean_1" 256 (by decide)) (by decide) (fit "vadd_3" 256 (by decide))⟩
  have frame32 : ∀ (x : RegionName) (off : Nat), x≠"vadd_3" ∨ 256≤off → s32.mem x off=s31.mem x off :=
    frameOriginal32 primitive 256 s31
  have words32 : MemoryAs s32 "vadd_3" 256 (fun _ => fp square32) := stageWordsOriginal32 primitive 256 s31 (by decide) words31
  have keep_vmasked_fill_32 : MemoryAs s32 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame32 (by decide) keep_vmasked_fill_31
  have keep_vmm_1_32 : MemoryAs s32 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame32 (by decide) keep_vmm_1_31
  have keep_vto_copy_4_32 : MemoryAs s32 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame32 (by decide) keep_vto_copy_4_31
  have keep_vto_copy_5_32 : MemoryAs s32 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame32 (by decide) keep_vto_copy_5_31
  have keep_vto_copy_6_32 : MemoryAs s32 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame32 (by decide) keep_vto_copy_6_31
  have keep_vmm_2_32 : MemoryAs s32 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame32 (by decide) keep_vmm_2_31
  have keep_vto_copy_18_32 : MemoryAs s32 "vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame32 (by decide) keep_vto_copy_18_31
  let pack33 := runOriginal33 primitive 256 s32
  let s33 := pack33.val
  have trace33 : Trace (model primitive) b original33.surfaceBody s32 s33 := by
    rw [←widthOriginal33_exact]
    exact ⟨pack33.property, safeOriginal33 primitive 256 s32 b (fit "vadd_3" 256 (by decide)) (by decide) (fit "vrsqrt_1" 256 (by decide))⟩
  have frame33 : ∀ (x : RegionName) (off : Nat), x≠"vrsqrt_1" ∨ 256≤off → s33.mem x off=s32.mem x off :=
    frameOriginal33 primitive 256 s32
  have words33 : MemoryAs s33 "vrsqrt_1" 256 (fun _ => fp inverse16) := stageWordsOriginal33 primitive 256 s32 (by decide) words32
  have keep_vmasked_fill_33 : MemoryAs s33 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame33 (by decide) keep_vmasked_fill_32
  have keep_vmm_1_33 : MemoryAs s33 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame33 (by decide) keep_vmm_1_32
  have keep_vto_copy_4_33 : MemoryAs s33 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame33 (by decide) keep_vto_copy_4_32
  have keep_vto_copy_5_33 : MemoryAs s33 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame33 (by decide) keep_vto_copy_5_32
  have keep_vto_copy_6_33 : MemoryAs s33 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame33 (by decide) keep_vto_copy_6_32
  have keep_vmm_2_33 : MemoryAs s33 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame33 (by decide) keep_vmm_2_32
  have keep_vto_copy_18_33 : MemoryAs s33 "vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame33 (by decide) keep_vto_copy_18_32
  let pack34 := runOriginal34 primitive 65536 s33
  let s34 := pack34.val
  have trace34 : Trace (model primitive) b original34.surfaceBody s33 s34 := by
    rw [←widthOriginal34_exact]
    exact ⟨pack34.property, safeOriginal34 primitive 65536 s33 b (fit "vto_copy_18" 65536 (by decide)) (fit "vrsqrt_1" 256 (by decide)) (by decide) (fit "vmul_9" 65536 (by decide))⟩
  have frame34 : ∀ (x : RegionName) (off : Nat), x≠"vmul_9" ∨ 65536≤off → s34.mem x off=s33.mem x off :=
    frameOriginal34 primitive 65536 s33
  have words34 : MemoryAs s34 "vmul_9" 65536 (fun _ => fp one32) := stageWordsOriginal34 primitive 65536 s33 (by decide) keep_vto_copy_18_33 words33
  have keep_vmasked_fill_34 : MemoryAs s34 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame34 (by decide) keep_vmasked_fill_33
  have keep_vmm_1_34 : MemoryAs s34 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame34 (by decide) keep_vmm_1_33
  have keep_vto_copy_4_34 : MemoryAs s34 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame34 (by decide) keep_vto_copy_4_33
  have keep_vto_copy_5_34 : MemoryAs s34 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame34 (by decide) keep_vto_copy_5_33
  have keep_vto_copy_6_34 : MemoryAs s34 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame34 (by decide) keep_vto_copy_6_33
  have keep_vmm_2_34 : MemoryAs s34 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame34 (by decide) keep_vmm_2_33
  let pack35 := runOriginal35 primitive 65536 s34
  let s35 := pack35.val
  have trace35 : Trace (model primitive) b original35.surfaceBody s34 s35 := by
    rw [←widthOriginal35_exact]
    exact ⟨pack35.property, safeOriginal35 primitive 65536 s34 b (fit "vto_copy_4" 256 (by decide)) (fit "vmul_9" 65536 (by decide)) (by decide) (fit "vmul_10" 65536 (by decide))⟩
  have frame35 : ∀ (x : RegionName) (off : Nat), x≠"vmul_10" ∨ 65536≤off → s35.mem x off=s34.mem x off :=
    frameOriginal35 primitive 65536 s34
  have words35 : MemoryAs s35 "vmul_10" 65536 (fun _ => fp one32) := stageWordsOriginal35 primitive 65536 s34 (by decide) keep_vto_copy_4_34 words34
  have keep_vmasked_fill_35 : MemoryAs s35 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame35 (by decide) keep_vmasked_fill_34
  have keep_vmm_1_35 : MemoryAs s35 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame35 (by decide) keep_vmm_1_34
  have keep_vto_copy_5_35 : MemoryAs s35 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame35 (by decide) keep_vto_copy_5_34
  have keep_vto_copy_6_35 : MemoryAs s35 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame35 (by decide) keep_vto_copy_6_34
  have keep_vmm_2_35 : MemoryAs s35 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame35 (by decide) keep_vmm_2_34
  let pack36 := runOriginal36 primitive 65536 s35
  let s36 := pack36.val
  have trace36 : Trace (model primitive) b original36.surfaceBody s35 s36 := by
    rw [←widthOriginal36_exact]
    exact ⟨pack36.property, safeOriginal36 primitive 65536 s35 b (fit "vmul_10" 65536 (by decide)) (by decide) (fit "vto_copy_19" 65536 (by decide))⟩
  have frame36 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_19" ∨ 65536≤off → s36.mem x off=s35.mem x off :=
    frameOriginal36 primitive 65536 s35
  have words36 : MemoryAs s36 "vto_copy_19" 65536 (fun _ => bf one16) := stageWordsOriginal36 primitive 65536 s35 (by decide) words35
  have keep_vmasked_fill_36 : MemoryAs s36 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame36 (by decide) keep_vmasked_fill_35
  have keep_vmm_1_36 : MemoryAs s36 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame36 (by decide) keep_vmm_1_35
  have keep_vto_copy_5_36 : MemoryAs s36 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame36 (by decide) keep_vto_copy_5_35
  have keep_vto_copy_6_36 : MemoryAs s36 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame36 (by decide) keep_vto_copy_6_35
  have keep_vmm_2_36 : MemoryAs s36 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame36 (by decide) keep_vmm_2_35
  obtain ⟨s37, trace37, frame37, words37⟩ := executeWordsOriginal37 primitive b s36 words36 keep_vto_copy_5_36 (fit "vto_copy_19" 65536 (by decide)) (fit "vto_copy_5" 524288 (by decide)) (fit "vmm_3" 524288 (by decide))
  have keep_vmasked_fill_37 : MemoryAs s37 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame37 (by decide) keep_vmasked_fill_36
  have keep_vmm_1_37 : MemoryAs s37 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame37 (by decide) keep_vmm_1_36
  have keep_vto_copy_6_37 : MemoryAs s37 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame37 (by decide) keep_vto_copy_6_36
  have keep_vmm_2_37 : MemoryAs s37 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame37 (by decide) keep_vmm_2_36
  refine ⟨s37,⟨trace28.concat (trace29.concat (trace30.concat (trace31.concat (trace32.concat (trace33.concat (trace34.concat (trace35.concat (trace36.concat (trace37))))))))),keep_vmasked_fill_37,keep_vmm_1_37,keep_vmm_2_37,words37,keep_vto_copy_6_37⟩,?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk3_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s37.mem r i = s36.mem r i := frame37 r i (Or.inl (other "vmm_3" (by decide)))
    _ = s35.mem r i := frame36 r i (Or.inl (other "vto_copy_19" (by decide)))
    _ = s34.mem r i := frame35 r i (Or.inl (other "vmul_10" (by decide)))
    _ = s33.mem r i := frame34 r i (Or.inl (other "vmul_9" (by decide)))
    _ = s32.mem r i := frame33 r i (Or.inl (other "vrsqrt_1" (by decide)))
    _ = s31.mem r i := frame32 r i (Or.inl (other "vadd_3" (by decide)))
    _ = s30.mem r i := frame31 r i (Or.inl (other "vmean_1" (by decide)))
    _ = s29.mem r i := frame30 r i (Or.inl (other "vpow_2" (by decide)))
    _ = s28.mem r i := frame29 r i (Or.inl (other "vto_copy_18" (by decide)))
    _ = s.mem r i := frame28 r i (Or.inl (other "vmm_2" (by decide)))

theorem original_chunk3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original28.surfaceBody ++
      original29.surfaceBody ++
      original30.surfaceBody ++
      original31.surfaceBody ++
      original32.surfaceBody ++
      original33.surfaceBody ++
      original34.surfaceBody ++
      original35.surfaceBody ++
      original36.surfaceBody ++
      original37.surfaceBody) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) := by
  have covered : original_chunk3_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ original_chunk3_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := original_chunk3_with_frame rest b cap s
    mem_input0 mem_vmasked_fill mem_vmm_1 mem_vto_copy_3 mem_vto_copy_4 mem_vto_copy_5 mem_vto_copy_6
  exact ⟨t,result⟩

#axiomsClean original_chunk3_with_frame

#axiomsClean original_chunk3

end
end VeriTile.Triton.FP.NonAbsorbWideScore
