import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate16MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate17Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate18Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate19Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate20Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate21Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate22Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate23Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate24Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate25MatrixStep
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

def candidate_chunk2_ports : List (RegionName × Nat) :=
  [("candidate_vadd_2", 256), ("candidate_vmean", 256), ("candidate_vmm", 65536), ("candidate_vmm_1", 393216),
   ("candidate_vmul_7", 65536), ("candidate_vmul_8", 65536), ("candidate_vpow_1", 65536), ("candidate_vrsqrt", 256),
   ("candidate_vto_copy", 131072), ("candidate_vto_copy_1", 256), ("candidate_vto_copy_16", 65536), ("candidate_vto_copy_17", 65536),
   ("candidate_vto_copy_2", 393216), ("input0", 131072)]

def candidate_chunk2_writes : List RegionName :=
  ["candidate_vmm", "candidate_vto_copy_16", "candidate_vpow_1", "candidate_vmean", "candidate_vadd_2", "candidate_vrsqrt", "candidate_vmul_7", "candidate_vmul_8", "candidate_vto_copy_17", "candidate_vmm_1"]

theorem candidate_chunk2_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk2_ports → n ≤ b r) (s : State Word)
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_1 : MemoryAs s "candidate_vto_copy_1" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_2 : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate16.surfaceBody ++
      candidate17.surfaceBody ++
      candidate18.surfaceBody ++
      candidate19.surfaceBody ++
      candidate20.surfaceBody ++
      candidate21.surfaceBody ++
      candidate22.surfaceBody ++
      candidate23.surfaceBody ++
      candidate24.surfaceBody ++
      candidate25.surfaceBody) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a))) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk2_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s16, trace16, frame16, words16⟩ := executeWordsCandidate16 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_candidate_vto_copy) (fit "input0" 131072 (by decide)) (fit "candidate_vto_copy" 131072 (by decide)) (fit "candidate_vmm" 65536 (by decide))
  have keep_candidate_vto_copy_1_16 : MemoryAs s16 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_1
  have keep_candidate_vto_copy_2_16 : MemoryAs s16 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_2
  have keep_candidate_vto_copy_3_16 : MemoryAs s16 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_3
  have keep_candidate_vto_copy_4_16 : MemoryAs s16 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_4
  have keep_candidate_vto_copy_5_16 : MemoryAs s16 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_16 : MemoryAs s16 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame16 (by decide) mem_candidate_vto_copy_6
  have keep_input0_16 : MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame16 (by decide) mem_input0
  let pack17 := runCandidate17 primitive 65536 s16
  let s17 := pack17.val
  have trace17 : Trace (model primitive) b candidate17.surfaceBody s16 s17 := by
    rw [←widthCandidate17_exact]
    exact ⟨pack17.property, safeCandidate17 primitive 65536 s16 b (fit "candidate_vmm" 65536 (by decide)) (by decide) (fit "candidate_vto_copy_16" 65536 (by decide))⟩
  have frame17 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_16" ∨ 65536≤off → s17.mem x off=s16.mem x off :=
    frameCandidate17 primitive 65536 s16
  have words17 : MemoryAs s17 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) := stageWordsCandidate17 primitive 65536 s16 (by decide) words16
  have keep_candidate_vto_copy_1_17 : MemoryAs s17 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_1_16
  have keep_candidate_vto_copy_2_17 : MemoryAs s17 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_2_16
  have keep_candidate_vto_copy_3_17 : MemoryAs s17 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_3_16
  have keep_candidate_vto_copy_4_17 : MemoryAs s17 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_4_16
  have keep_candidate_vto_copy_5_17 : MemoryAs s17 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_5_16
  have keep_candidate_vto_copy_6_17 : MemoryAs s17 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame17 (by decide) keep_candidate_vto_copy_6_16
  have keep_input0_17 : MemoryAs s17 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame17 (by decide) keep_input0_16
  let pack18 := runCandidate18 primitive 65536 s17
  let s18 := pack18.val
  have trace18 : Trace (model primitive) b candidate18.surfaceBody s17 s18 := by
    rw [←widthCandidate18_exact]
    exact ⟨pack18.property, safeCandidate18 primitive 65536 s17 b (fit "candidate_vto_copy_16" 65536 (by decide)) (by decide) (fit "candidate_vpow_1" 65536 (by decide))⟩
  have frame18 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vpow_1" ∨ 65536≤off → s18.mem x off=s17.mem x off :=
    frameCandidate18 primitive 65536 s17
  have words18 : MemoryAs s18 "candidate_vpow_1" 65536 (fun _ => fp square32) := stageWordsCandidate18 primitive 65536 s17 (by decide) words17
  have keep_candidate_vto_copy_1_18 : MemoryAs s18 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_1_17
  have keep_candidate_vto_copy_2_18 : MemoryAs s18 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_2_17
  have keep_candidate_vto_copy_3_18 : MemoryAs s18 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_3_17
  have keep_candidate_vto_copy_4_18 : MemoryAs s18 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_4_17
  have keep_candidate_vto_copy_5_18 : MemoryAs s18 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_5_17
  have keep_candidate_vto_copy_6_18 : MemoryAs s18 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame18 (by decide) keep_candidate_vto_copy_6_17
  have keep_input0_18 : MemoryAs s18 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame18 (by decide) keep_input0_17
  have keep_candidate_vto_copy_16_18 : MemoryAs s18 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame18 (by decide) words17
  let pack19 := runCandidate19 primitive 256 s18
  let s19 := pack19.val
  have trace19 : Trace (model primitive) b candidate19.surfaceBody s18 s19 := by
    rw [←widthCandidate19_exact]
    exact ⟨pack19.property, safeCandidate19 primitive 256 s18 b (fit "candidate_vpow_1" 65536 (by decide)) (by decide) (fit "candidate_vmean" 256 (by decide))⟩
  have frame19 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmean" ∨ 256≤off → s19.mem x off=s18.mem x off :=
    frameCandidate19 primitive 256 s18
  have words19 : MemoryAs s19 "candidate_vmean" 256 (fun _ => fp square32) := stageWordsCandidate19 primitive 256 s18 (by decide) words18
  have keep_candidate_vto_copy_1_19 : MemoryAs s19 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_1_18
  have keep_candidate_vto_copy_2_19 : MemoryAs s19 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_2_18
  have keep_candidate_vto_copy_3_19 : MemoryAs s19 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_3_18
  have keep_candidate_vto_copy_4_19 : MemoryAs s19 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_4_18
  have keep_candidate_vto_copy_5_19 : MemoryAs s19 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_5_18
  have keep_candidate_vto_copy_6_19 : MemoryAs s19 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_6_18
  have keep_input0_19 : MemoryAs s19 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame19 (by decide) keep_input0_18
  have keep_candidate_vto_copy_16_19 : MemoryAs s19 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame19 (by decide) keep_candidate_vto_copy_16_18
  let pack20 := runCandidate20 primitive 256 s19
  let s20 := pack20.val
  have trace20 : Trace (model primitive) b candidate20.surfaceBody s19 s20 := by
    rw [←widthCandidate20_exact]
    exact ⟨pack20.property, safeCandidate20 primitive 256 s19 b (fit "candidate_vmean" 256 (by decide)) (by decide) (fit "candidate_vadd_2" 256 (by decide))⟩
  have frame20 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_2" ∨ 256≤off → s20.mem x off=s19.mem x off :=
    frameCandidate20 primitive 256 s19
  have words20 : MemoryAs s20 "candidate_vadd_2" 256 (fun _ => fp square32) := stageWordsCandidate20 primitive 256 s19 (by decide) words19
  have keep_candidate_vto_copy_1_20 : MemoryAs s20 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_1_19
  have keep_candidate_vto_copy_2_20 : MemoryAs s20 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_2_19
  have keep_candidate_vto_copy_3_20 : MemoryAs s20 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_3_19
  have keep_candidate_vto_copy_4_20 : MemoryAs s20 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_4_19
  have keep_candidate_vto_copy_5_20 : MemoryAs s20 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_5_19
  have keep_candidate_vto_copy_6_20 : MemoryAs s20 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_6_19
  have keep_input0_20 : MemoryAs s20 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame20 (by decide) keep_input0_19
  have keep_candidate_vto_copy_16_20 : MemoryAs s20 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame20 (by decide) keep_candidate_vto_copy_16_19
  let pack21 := runCandidate21 primitive 256 s20
  let s21 := pack21.val
  have trace21 : Trace (model primitive) b candidate21.surfaceBody s20 s21 := by
    rw [←widthCandidate21_exact]
    exact ⟨pack21.property, safeCandidate21 primitive 256 s20 b (fit "candidate_vadd_2" 256 (by decide)) (by decide) (fit "candidate_vrsqrt" 256 (by decide))⟩
  have frame21 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vrsqrt" ∨ 256≤off → s21.mem x off=s20.mem x off :=
    frameCandidate21 primitive 256 s20
  have words21 : MemoryAs s21 "candidate_vrsqrt" 256 (fun _ => fp inverse16) := stageWordsCandidate21 primitive 256 s20 (by decide) words20
  have keep_candidate_vto_copy_1_21 : MemoryAs s21 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_1_20
  have keep_candidate_vto_copy_2_21 : MemoryAs s21 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_2_20
  have keep_candidate_vto_copy_3_21 : MemoryAs s21 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_3_20
  have keep_candidate_vto_copy_4_21 : MemoryAs s21 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_4_20
  have keep_candidate_vto_copy_5_21 : MemoryAs s21 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_5_20
  have keep_candidate_vto_copy_6_21 : MemoryAs s21 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_6_20
  have keep_input0_21 : MemoryAs s21 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame21 (by decide) keep_input0_20
  have keep_candidate_vto_copy_16_21 : MemoryAs s21 "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame21 (by decide) keep_candidate_vto_copy_16_20
  let pack22 := runCandidate22 primitive 65536 s21
  let s22 := pack22.val
  have trace22 : Trace (model primitive) b candidate22.surfaceBody s21 s22 := by
    rw [←widthCandidate22_exact]
    exact ⟨pack22.property, safeCandidate22 primitive 65536 s21 b (fit "candidate_vto_copy_16" 65536 (by decide)) (fit "candidate_vrsqrt" 256 (by decide)) (by decide) (fit "candidate_vmul_7" 65536 (by decide))⟩
  have frame22 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_7" ∨ 65536≤off → s22.mem x off=s21.mem x off :=
    frameCandidate22 primitive 65536 s21
  have words22 : MemoryAs s22 "candidate_vmul_7" 65536 (fun _ => fp one32) := stageWordsCandidate22 primitive 65536 s21 (by decide) keep_candidate_vto_copy_16_21 words21
  have keep_candidate_vto_copy_1_22 : MemoryAs s22 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_1_21
  have keep_candidate_vto_copy_2_22 : MemoryAs s22 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_2_21
  have keep_candidate_vto_copy_3_22 : MemoryAs s22 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_3_21
  have keep_candidate_vto_copy_4_22 : MemoryAs s22 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_4_21
  have keep_candidate_vto_copy_5_22 : MemoryAs s22 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_5_21
  have keep_candidate_vto_copy_6_22 : MemoryAs s22 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame22 (by decide) keep_candidate_vto_copy_6_21
  have keep_input0_22 : MemoryAs s22 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame22 (by decide) keep_input0_21
  let pack23 := runCandidate23 primitive 65536 s22
  let s23 := pack23.val
  have trace23 : Trace (model primitive) b candidate23.surfaceBody s22 s23 := by
    rw [←widthCandidate23_exact]
    exact ⟨pack23.property, safeCandidate23 primitive 65536 s22 b (fit "candidate_vto_copy_1" 256 (by decide)) (fit "candidate_vmul_7" 65536 (by decide)) (by decide) (fit "candidate_vmul_8" 65536 (by decide))⟩
  have frame23 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_8" ∨ 65536≤off → s23.mem x off=s22.mem x off :=
    frameCandidate23 primitive 65536 s22
  have words23 : MemoryAs s23 "candidate_vmul_8" 65536 (fun _ => fp one32) := stageWordsCandidate23 primitive 65536 s22 (by decide) keep_candidate_vto_copy_1_22 words22
  have keep_candidate_vto_copy_2_23 : MemoryAs s23 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame23 (by decide) keep_candidate_vto_copy_2_22
  have keep_candidate_vto_copy_3_23 : MemoryAs s23 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame23 (by decide) keep_candidate_vto_copy_3_22
  have keep_candidate_vto_copy_4_23 : MemoryAs s23 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame23 (by decide) keep_candidate_vto_copy_4_22
  have keep_candidate_vto_copy_5_23 : MemoryAs s23 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame23 (by decide) keep_candidate_vto_copy_5_22
  have keep_candidate_vto_copy_6_23 : MemoryAs s23 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame23 (by decide) keep_candidate_vto_copy_6_22
  have keep_input0_23 : MemoryAs s23 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame23 (by decide) keep_input0_22
  let pack24 := runCandidate24 primitive 65536 s23
  let s24 := pack24.val
  have trace24 : Trace (model primitive) b candidate24.surfaceBody s23 s24 := by
    rw [←widthCandidate24_exact]
    exact ⟨pack24.property, safeCandidate24 primitive 65536 s23 b (fit "candidate_vmul_8" 65536 (by decide)) (by decide) (fit "candidate_vto_copy_17" 65536 (by decide))⟩
  have frame24 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_17" ∨ 65536≤off → s24.mem x off=s23.mem x off :=
    frameCandidate24 primitive 65536 s23
  have words24 : MemoryAs s24 "candidate_vto_copy_17" 65536 (fun _ => bf one16) := stageWordsCandidate24 primitive 65536 s23 (by decide) words23
  have keep_candidate_vto_copy_2_24 : MemoryAs s24 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame24 (by decide) keep_candidate_vto_copy_2_23
  have keep_candidate_vto_copy_3_24 : MemoryAs s24 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame24 (by decide) keep_candidate_vto_copy_3_23
  have keep_candidate_vto_copy_4_24 : MemoryAs s24 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame24 (by decide) keep_candidate_vto_copy_4_23
  have keep_candidate_vto_copy_5_24 : MemoryAs s24 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame24 (by decide) keep_candidate_vto_copy_5_23
  have keep_candidate_vto_copy_6_24 : MemoryAs s24 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame24 (by decide) keep_candidate_vto_copy_6_23
  have keep_input0_24 : MemoryAs s24 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame24 (by decide) keep_input0_23
  obtain ⟨s25, trace25, frame25, words25⟩ := executeWordsCandidate25 primitive b s24 words24 keep_candidate_vto_copy_2_24 (fit "candidate_vto_copy_17" 65536 (by decide)) (fit "candidate_vto_copy_2" 393216 (by decide)) (fit "candidate_vmm_1" 393216 (by decide))
  have keep_candidate_vto_copy_3_25 : MemoryAs s25 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame25 (by decide) keep_candidate_vto_copy_3_24
  have keep_candidate_vto_copy_4_25 : MemoryAs s25 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame25 (by decide) keep_candidate_vto_copy_4_24
  have keep_candidate_vto_copy_5_25 : MemoryAs s25 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame25 (by decide) keep_candidate_vto_copy_5_24
  have keep_candidate_vto_copy_6_25 : MemoryAs s25 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame25 (by decide) keep_candidate_vto_copy_6_24
  have keep_input0_25 : MemoryAs s25 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame25 (by decide) keep_input0_24
  refine ⟨s25,⟨trace16.concat (trace17.concat (trace18.concat (trace19.concat (trace20.concat (trace21.concat (trace22.concat (trace23.concat (trace24.concat (trace25))))))))),words25,keep_candidate_vto_copy_3_25,keep_candidate_vto_copy_4_25,keep_candidate_vto_copy_5_25,keep_candidate_vto_copy_6_25,keep_input0_25⟩,?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk2_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s25.mem r i = s24.mem r i := frame25 r i (Or.inl (other "candidate_vmm_1" (by decide)))
    _ = s23.mem r i := frame24 r i (Or.inl (other "candidate_vto_copy_17" (by decide)))
    _ = s22.mem r i := frame23 r i (Or.inl (other "candidate_vmul_8" (by decide)))
    _ = s21.mem r i := frame22 r i (Or.inl (other "candidate_vmul_7" (by decide)))
    _ = s20.mem r i := frame21 r i (Or.inl (other "candidate_vrsqrt" (by decide)))
    _ = s19.mem r i := frame20 r i (Or.inl (other "candidate_vadd_2" (by decide)))
    _ = s18.mem r i := frame19 r i (Or.inl (other "candidate_vmean" (by decide)))
    _ = s17.mem r i := frame18 r i (Or.inl (other "candidate_vpow_1" (by decide)))
    _ = s16.mem r i := frame17 r i (Or.inl (other "candidate_vto_copy_16" (by decide)))
    _ = s.mem r i := frame16 r i (Or.inl (other "candidate_vmm" (by decide)))

theorem candidate_chunk2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_1 : MemoryAs s "candidate_vto_copy_1" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_2 : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate16.surfaceBody ++
      candidate17.surfaceBody ++
      candidate18.surfaceBody ++
      candidate19.surfaceBody ++
      candidate20.surfaceBody ++
      candidate21.surfaceBody ++
      candidate22.surfaceBody ++
      candidate23.surfaceBody ++
      candidate24.surfaceBody ++
      candidate25.surfaceBody) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  have covered : candidate_chunk2_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ candidate_chunk2_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := candidate_chunk2_with_frame rest b cap s
    mem_candidate_vto_copy mem_candidate_vto_copy_1 mem_candidate_vto_copy_2 mem_candidate_vto_copy_3 mem_candidate_vto_copy_4 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6 mem_input0
  exact ⟨t,result⟩

#axiomsClean candidate_chunk2_with_frame

#axiomsClean candidate_chunk2

end
end VeriTile.Triton.FP.NonAbsorbWideScore
