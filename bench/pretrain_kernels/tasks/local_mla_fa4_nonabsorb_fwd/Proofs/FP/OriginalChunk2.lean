import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original18MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original19Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original20Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original21Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original22Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original23Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original24Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original25Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original26Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original27MatrixStep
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

def original_chunk2_ports : List (RegionName × Nat) :=
  [("input0", 131072), ("vadd_2", 256), ("vmean", 256), ("vmm", 65536),
   ("vmm_1", 393216), ("vmul_7", 65536), ("vmul_8", 65536), ("vpow_1", 65536),
   ("vrsqrt", 256), ("vto_copy", 131072), ("vto_copy_1", 256), ("vto_copy_16", 65536),
   ("vto_copy_17", 65536), ("vto_copy_2", 393216)]

def original_chunk2_writes : List RegionName :=
  ["vmm", "vto_copy_16", "vpow_1", "vmean", "vadd_2", "vrsqrt", "vmul_7", "vmul_8", "vto_copy_17", "vmm_1"]

theorem original_chunk2_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk2_ports → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_1 : MemoryAs s "vto_copy_1" 256 (fun i => bf one16))
    (mem_vto_copy_2 : MemoryAs s "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original18.surfaceBody ++
      original19.surfaceBody ++
      original20.surfaceBody ++
      original21.surfaceBody ++
      original22.surfaceBody ++
      original23.surfaceBody ++
      original24.surfaceBody ++
      original25.surfaceBody ++
      original26.surfaceBody ++
      original27.surfaceBody) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk2_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s18, trace18, frame18, words18⟩ := executeWordsOriginal18 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_vto_copy) (fit "input0" 131072 (by decide)) (fit "vto_copy" 131072 (by decide)) (fit "vmm" 65536 (by decide))
  have keep_input0_18 : MemoryAs s18 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame18 (by decide) mem_input0
  have keep_vmasked_fill_18 : MemoryAs s18 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame18 (by decide) mem_vmasked_fill
  have keep_vto_copy_1_18 : MemoryAs s18 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame18 (by decide) mem_vto_copy_1
  have keep_vto_copy_2_18 : MemoryAs s18 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame18 (by decide) mem_vto_copy_2
  have keep_vto_copy_3_18 : MemoryAs s18 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame18 (by decide) mem_vto_copy_3
  have keep_vto_copy_4_18 : MemoryAs s18 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame18 (by decide) mem_vto_copy_4
  have keep_vto_copy_5_18 : MemoryAs s18 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame18 (by decide) mem_vto_copy_5
  have keep_vto_copy_6_18 : MemoryAs s18 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame18 (by decide) mem_vto_copy_6
  let pack19 := runOriginal19 primitive 65536 s18
  let s19 := pack19.val
  have trace19 : Trace (model primitive) b original19.surfaceBody s18 s19 := by
    rw [←widthOriginal19_exact]
    exact ⟨pack19.property, safeOriginal19 primitive 65536 s18 b (fit "vmm" 65536 (by decide)) (by decide) (fit "vto_copy_16" 65536 (by decide))⟩
  have frame19 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_16" ∨ 65536≤off → s19.mem x off=s18.mem x off :=
    frameOriginal19 primitive 65536 s18
  have words19 : MemoryAs s19 "vto_copy_16" 65536 (fun _ => fp sixteen32) := stageWordsOriginal19 primitive 65536 s18 (by decide) words18
  have keep_input0_19 : MemoryAs s19 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame19 (by decide) keep_input0_18
  have keep_vmasked_fill_19 : MemoryAs s19 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame19 (by decide) keep_vmasked_fill_18
  have keep_vto_copy_1_19 : MemoryAs s19 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame19 (by decide) keep_vto_copy_1_18
  have keep_vto_copy_2_19 : MemoryAs s19 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame19 (by decide) keep_vto_copy_2_18
  have keep_vto_copy_3_19 : MemoryAs s19 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame19 (by decide) keep_vto_copy_3_18
  have keep_vto_copy_4_19 : MemoryAs s19 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame19 (by decide) keep_vto_copy_4_18
  have keep_vto_copy_5_19 : MemoryAs s19 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame19 (by decide) keep_vto_copy_5_18
  have keep_vto_copy_6_19 : MemoryAs s19 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame19 (by decide) keep_vto_copy_6_18
  let pack20 := runOriginal20 primitive 65536 s19
  let s20 := pack20.val
  have trace20 : Trace (model primitive) b original20.surfaceBody s19 s20 := by
    rw [←widthOriginal20_exact]
    exact ⟨pack20.property, safeOriginal20 primitive 65536 s19 b (fit "vto_copy_16" 65536 (by decide)) (by decide) (fit "vpow_1" 65536 (by decide))⟩
  have frame20 : ∀ (x : RegionName) (off : Nat), x≠"vpow_1" ∨ 65536≤off → s20.mem x off=s19.mem x off :=
    frameOriginal20 primitive 65536 s19
  have words20 : MemoryAs s20 "vpow_1" 65536 (fun _ => fp square32) := stageWordsOriginal20 primitive 65536 s19 (by decide) words19
  have keep_input0_20 : MemoryAs s20 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame20 (by decide) keep_input0_19
  have keep_vmasked_fill_20 : MemoryAs s20 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame20 (by decide) keep_vmasked_fill_19
  have keep_vto_copy_1_20 : MemoryAs s20 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame20 (by decide) keep_vto_copy_1_19
  have keep_vto_copy_2_20 : MemoryAs s20 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame20 (by decide) keep_vto_copy_2_19
  have keep_vto_copy_3_20 : MemoryAs s20 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame20 (by decide) keep_vto_copy_3_19
  have keep_vto_copy_4_20 : MemoryAs s20 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame20 (by decide) keep_vto_copy_4_19
  have keep_vto_copy_5_20 : MemoryAs s20 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame20 (by decide) keep_vto_copy_5_19
  have keep_vto_copy_6_20 : MemoryAs s20 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame20 (by decide) keep_vto_copy_6_19
  have keep_vto_copy_16_20 : MemoryAs s20 "vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame20 (by decide) words19
  let pack21 := runOriginal21 primitive 256 s20
  let s21 := pack21.val
  have trace21 : Trace (model primitive) b original21.surfaceBody s20 s21 := by
    rw [←widthOriginal21_exact]
    exact ⟨pack21.property, safeOriginal21 primitive 256 s20 b (fit "vpow_1" 65536 (by decide)) (by decide) (fit "vmean" 256 (by decide))⟩
  have frame21 : ∀ (x : RegionName) (off : Nat), x≠"vmean" ∨ 256≤off → s21.mem x off=s20.mem x off :=
    frameOriginal21 primitive 256 s20
  have words21 : MemoryAs s21 "vmean" 256 (fun _ => fp square32) := stageWordsOriginal21 primitive 256 s20 (by decide) words20
  have keep_input0_21 : MemoryAs s21 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame21 (by decide) keep_input0_20
  have keep_vmasked_fill_21 : MemoryAs s21 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame21 (by decide) keep_vmasked_fill_20
  have keep_vto_copy_1_21 : MemoryAs s21 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame21 (by decide) keep_vto_copy_1_20
  have keep_vto_copy_2_21 : MemoryAs s21 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame21 (by decide) keep_vto_copy_2_20
  have keep_vto_copy_3_21 : MemoryAs s21 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame21 (by decide) keep_vto_copy_3_20
  have keep_vto_copy_4_21 : MemoryAs s21 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame21 (by decide) keep_vto_copy_4_20
  have keep_vto_copy_5_21 : MemoryAs s21 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame21 (by decide) keep_vto_copy_5_20
  have keep_vto_copy_6_21 : MemoryAs s21 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame21 (by decide) keep_vto_copy_6_20
  have keep_vto_copy_16_21 : MemoryAs s21 "vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame21 (by decide) keep_vto_copy_16_20
  let pack22 := runOriginal22 primitive 256 s21
  let s22 := pack22.val
  have trace22 : Trace (model primitive) b original22.surfaceBody s21 s22 := by
    rw [←widthOriginal22_exact]
    exact ⟨pack22.property, safeOriginal22 primitive 256 s21 b (fit "vmean" 256 (by decide)) (by decide) (fit "vadd_2" 256 (by decide))⟩
  have frame22 : ∀ (x : RegionName) (off : Nat), x≠"vadd_2" ∨ 256≤off → s22.mem x off=s21.mem x off :=
    frameOriginal22 primitive 256 s21
  have words22 : MemoryAs s22 "vadd_2" 256 (fun _ => fp square32) := stageWordsOriginal22 primitive 256 s21 (by decide) words21
  have keep_input0_22 : MemoryAs s22 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame22 (by decide) keep_input0_21
  have keep_vmasked_fill_22 : MemoryAs s22 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame22 (by decide) keep_vmasked_fill_21
  have keep_vto_copy_1_22 : MemoryAs s22 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame22 (by decide) keep_vto_copy_1_21
  have keep_vto_copy_2_22 : MemoryAs s22 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame22 (by decide) keep_vto_copy_2_21
  have keep_vto_copy_3_22 : MemoryAs s22 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame22 (by decide) keep_vto_copy_3_21
  have keep_vto_copy_4_22 : MemoryAs s22 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame22 (by decide) keep_vto_copy_4_21
  have keep_vto_copy_5_22 : MemoryAs s22 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame22 (by decide) keep_vto_copy_5_21
  have keep_vto_copy_6_22 : MemoryAs s22 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame22 (by decide) keep_vto_copy_6_21
  have keep_vto_copy_16_22 : MemoryAs s22 "vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame22 (by decide) keep_vto_copy_16_21
  let pack23 := runOriginal23 primitive 256 s22
  let s23 := pack23.val
  have trace23 : Trace (model primitive) b original23.surfaceBody s22 s23 := by
    rw [←widthOriginal23_exact]
    exact ⟨pack23.property, safeOriginal23 primitive 256 s22 b (fit "vadd_2" 256 (by decide)) (by decide) (fit "vrsqrt" 256 (by decide))⟩
  have frame23 : ∀ (x : RegionName) (off : Nat), x≠"vrsqrt" ∨ 256≤off → s23.mem x off=s22.mem x off :=
    frameOriginal23 primitive 256 s22
  have words23 : MemoryAs s23 "vrsqrt" 256 (fun _ => fp inverse16) := stageWordsOriginal23 primitive 256 s22 (by decide) words22
  have keep_input0_23 : MemoryAs s23 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame23 (by decide) keep_input0_22
  have keep_vmasked_fill_23 : MemoryAs s23 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame23 (by decide) keep_vmasked_fill_22
  have keep_vto_copy_1_23 : MemoryAs s23 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame23 (by decide) keep_vto_copy_1_22
  have keep_vto_copy_2_23 : MemoryAs s23 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame23 (by decide) keep_vto_copy_2_22
  have keep_vto_copy_3_23 : MemoryAs s23 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame23 (by decide) keep_vto_copy_3_22
  have keep_vto_copy_4_23 : MemoryAs s23 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame23 (by decide) keep_vto_copy_4_22
  have keep_vto_copy_5_23 : MemoryAs s23 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame23 (by decide) keep_vto_copy_5_22
  have keep_vto_copy_6_23 : MemoryAs s23 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame23 (by decide) keep_vto_copy_6_22
  have keep_vto_copy_16_23 : MemoryAs s23 "vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame23 (by decide) keep_vto_copy_16_22
  let pack24 := runOriginal24 primitive 65536 s23
  let s24 := pack24.val
  have trace24 : Trace (model primitive) b original24.surfaceBody s23 s24 := by
    rw [←widthOriginal24_exact]
    exact ⟨pack24.property, safeOriginal24 primitive 65536 s23 b (fit "vto_copy_16" 65536 (by decide)) (fit "vrsqrt" 256 (by decide)) (by decide) (fit "vmul_7" 65536 (by decide))⟩
  have frame24 : ∀ (x : RegionName) (off : Nat), x≠"vmul_7" ∨ 65536≤off → s24.mem x off=s23.mem x off :=
    frameOriginal24 primitive 65536 s23
  have words24 : MemoryAs s24 "vmul_7" 65536 (fun _ => fp one32) := stageWordsOriginal24 primitive 65536 s23 (by decide) keep_vto_copy_16_23 words23
  have keep_input0_24 : MemoryAs s24 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame24 (by decide) keep_input0_23
  have keep_vmasked_fill_24 : MemoryAs s24 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame24 (by decide) keep_vmasked_fill_23
  have keep_vto_copy_1_24 : MemoryAs s24 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame24 (by decide) keep_vto_copy_1_23
  have keep_vto_copy_2_24 : MemoryAs s24 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame24 (by decide) keep_vto_copy_2_23
  have keep_vto_copy_3_24 : MemoryAs s24 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame24 (by decide) keep_vto_copy_3_23
  have keep_vto_copy_4_24 : MemoryAs s24 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame24 (by decide) keep_vto_copy_4_23
  have keep_vto_copy_5_24 : MemoryAs s24 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame24 (by decide) keep_vto_copy_5_23
  have keep_vto_copy_6_24 : MemoryAs s24 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame24 (by decide) keep_vto_copy_6_23
  let pack25 := runOriginal25 primitive 65536 s24
  let s25 := pack25.val
  have trace25 : Trace (model primitive) b original25.surfaceBody s24 s25 := by
    rw [←widthOriginal25_exact]
    exact ⟨pack25.property, safeOriginal25 primitive 65536 s24 b (fit "vto_copy_1" 256 (by decide)) (fit "vmul_7" 65536 (by decide)) (by decide) (fit "vmul_8" 65536 (by decide))⟩
  have frame25 : ∀ (x : RegionName) (off : Nat), x≠"vmul_8" ∨ 65536≤off → s25.mem x off=s24.mem x off :=
    frameOriginal25 primitive 65536 s24
  have words25 : MemoryAs s25 "vmul_8" 65536 (fun _ => fp one32) := stageWordsOriginal25 primitive 65536 s24 (by decide) keep_vto_copy_1_24 words24
  have keep_input0_25 : MemoryAs s25 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame25 (by decide) keep_input0_24
  have keep_vmasked_fill_25 : MemoryAs s25 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame25 (by decide) keep_vmasked_fill_24
  have keep_vto_copy_2_25 : MemoryAs s25 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame25 (by decide) keep_vto_copy_2_24
  have keep_vto_copy_3_25 : MemoryAs s25 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame25 (by decide) keep_vto_copy_3_24
  have keep_vto_copy_4_25 : MemoryAs s25 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame25 (by decide) keep_vto_copy_4_24
  have keep_vto_copy_5_25 : MemoryAs s25 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame25 (by decide) keep_vto_copy_5_24
  have keep_vto_copy_6_25 : MemoryAs s25 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame25 (by decide) keep_vto_copy_6_24
  let pack26 := runOriginal26 primitive 65536 s25
  let s26 := pack26.val
  have trace26 : Trace (model primitive) b original26.surfaceBody s25 s26 := by
    rw [←widthOriginal26_exact]
    exact ⟨pack26.property, safeOriginal26 primitive 65536 s25 b (fit "vmul_8" 65536 (by decide)) (by decide) (fit "vto_copy_17" 65536 (by decide))⟩
  have frame26 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_17" ∨ 65536≤off → s26.mem x off=s25.mem x off :=
    frameOriginal26 primitive 65536 s25
  have words26 : MemoryAs s26 "vto_copy_17" 65536 (fun _ => bf one16) := stageWordsOriginal26 primitive 65536 s25 (by decide) words25
  have keep_input0_26 : MemoryAs s26 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame26 (by decide) keep_input0_25
  have keep_vmasked_fill_26 : MemoryAs s26 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame26 (by decide) keep_vmasked_fill_25
  have keep_vto_copy_2_26 : MemoryAs s26 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame26 (by decide) keep_vto_copy_2_25
  have keep_vto_copy_3_26 : MemoryAs s26 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame26 (by decide) keep_vto_copy_3_25
  have keep_vto_copy_4_26 : MemoryAs s26 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame26 (by decide) keep_vto_copy_4_25
  have keep_vto_copy_5_26 : MemoryAs s26 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame26 (by decide) keep_vto_copy_5_25
  have keep_vto_copy_6_26 : MemoryAs s26 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame26 (by decide) keep_vto_copy_6_25
  obtain ⟨s27, trace27, frame27, words27⟩ := executeWordsOriginal27 primitive b s26 words26 keep_vto_copy_2_26 (fit "vto_copy_17" 65536 (by decide)) (fit "vto_copy_2" 393216 (by decide)) (fit "vmm_1" 393216 (by decide))
  have keep_input0_27 : MemoryAs s27 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame27 (by decide) keep_input0_26
  have keep_vmasked_fill_27 : MemoryAs s27 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame27 (by decide) keep_vmasked_fill_26
  have keep_vto_copy_3_27 : MemoryAs s27 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame27 (by decide) keep_vto_copy_3_26
  have keep_vto_copy_4_27 : MemoryAs s27 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame27 (by decide) keep_vto_copy_4_26
  have keep_vto_copy_5_27 : MemoryAs s27 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame27 (by decide) keep_vto_copy_5_26
  have keep_vto_copy_6_27 : MemoryAs s27 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame27 (by decide) keep_vto_copy_6_26
  refine ⟨s27,⟨trace18.concat (trace19.concat (trace20.concat (trace21.concat (trace22.concat (trace23.concat (trace24.concat (trace25.concat (trace26.concat (trace27))))))))),keep_input0_27,keep_vmasked_fill_27,words27,keep_vto_copy_3_27,keep_vto_copy_4_27,keep_vto_copy_5_27,keep_vto_copy_6_27⟩,?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk2_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s27.mem r i = s26.mem r i := frame27 r i (Or.inl (other "vmm_1" (by decide)))
    _ = s25.mem r i := frame26 r i (Or.inl (other "vto_copy_17" (by decide)))
    _ = s24.mem r i := frame25 r i (Or.inl (other "vmul_8" (by decide)))
    _ = s23.mem r i := frame24 r i (Or.inl (other "vmul_7" (by decide)))
    _ = s22.mem r i := frame23 r i (Or.inl (other "vrsqrt" (by decide)))
    _ = s21.mem r i := frame22 r i (Or.inl (other "vadd_2" (by decide)))
    _ = s20.mem r i := frame21 r i (Or.inl (other "vmean" (by decide)))
    _ = s19.mem r i := frame20 r i (Or.inl (other "vpow_1" (by decide)))
    _ = s18.mem r i := frame19 r i (Or.inl (other "vto_copy_16" (by decide)))
    _ = s.mem r i := frame18 r i (Or.inl (other "vmm" (by decide)))

theorem original_chunk2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_1 : MemoryAs s "vto_copy_1" 256 (fun i => bf one16))
    (mem_vto_copy_2 : MemoryAs s "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_vto_copy_3 : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_vto_copy_4 : MemoryAs s "vto_copy_4" 256 (fun i => bf one16))
    (mem_vto_copy_5 : MemoryAs s "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original18.surfaceBody ++
      original19.surfaceBody ++
      original20.surfaceBody ++
      original21.surfaceBody ++
      original22.surfaceBody ++
      original23.surfaceBody ++
      original24.surfaceBody ++
      original25.surfaceBody ++
      original26.surfaceBody ++
      original27.surfaceBody) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) := by
  have covered : original_chunk2_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ original_chunk2_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := original_chunk2_with_frame rest b cap s
    mem_input0 mem_vmasked_fill mem_vto_copy mem_vto_copy_1 mem_vto_copy_2 mem_vto_copy_3 mem_vto_copy_4 mem_vto_copy_5 mem_vto_copy_6
  exact ⟨t,result⟩

#axiomsClean original_chunk2_with_frame

#axiomsClean original_chunk2

end
end VeriTile.Triton.FP.NonAbsorbWideScore
