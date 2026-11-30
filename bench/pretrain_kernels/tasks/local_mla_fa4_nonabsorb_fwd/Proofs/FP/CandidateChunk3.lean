import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate26MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate27Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate28Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate29Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate30Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate31Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate32Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate33Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate34Words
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

def candidate_chunk3_ports : List (RegionName × Nat) :=
  [("candidate_vadd_3", 256), ("candidate_vmean_1", 256), ("candidate_vmm_2", 81920), ("candidate_vmul_10", 65536),
   ("candidate_vmul_9", 65536), ("candidate_vpow_2", 65536), ("candidate_vrsqrt_1", 256), ("candidate_vto_copy_18", 65536),
   ("candidate_vto_copy_19", 65536), ("candidate_vto_copy_3", 163840), ("candidate_vto_copy_4", 256), ("input0", 131072)]

def candidate_chunk3_writes : List RegionName :=
  ["candidate_vmm_2", "candidate_vto_copy_18", "candidate_vpow_2", "candidate_vmean_1", "candidate_vadd_3", "candidate_vrsqrt_1", "candidate_vmul_9", "candidate_vmul_10", "candidate_vto_copy_19"]

theorem candidate_chunk3_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk3_ports → n ≤ b r) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate26.surfaceBody ++
      candidate27.surfaceBody ++
      candidate28.surfaceBody ++
      candidate29.surfaceBody ++
      candidate30.surfaceBody ++
      candidate31.surfaceBody ++
      candidate32.surfaceBody ++
      candidate33.surfaceBody ++
      candidate34.surfaceBody) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk3_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s26, trace26, frame26, words26⟩ := executeWordsCandidate26 primitive b s mem_input0 (by simpa only [initialLatent,decide_eq_true_eq] using mem_candidate_vto_copy_3) (fit "input0" 131072 (by decide)) (fit "candidate_vto_copy_3" 163840 (by decide)) (fit "candidate_vmm_2" 81920 (by decide))
  have keep_candidate_vmm_1_26 : MemoryAs s26 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame26 (by decide) mem_candidate_vmm_1
  have keep_candidate_vto_copy_4_26 : MemoryAs s26 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame26 (by decide) mem_candidate_vto_copy_4
  have keep_candidate_vto_copy_5_26 : MemoryAs s26 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame26 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_26 : MemoryAs s26 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame26 (by decide) mem_candidate_vto_copy_6
  let pack27 := runCandidate27 primitive 65536 s26
  let s27 := pack27.val
  have trace27 : Trace (model primitive) b candidate27.surfaceBody s26 s27 := by
    rw [←widthCandidate27_exact]
    exact ⟨pack27.property, safeCandidate27 primitive 65536 s26 b (fit "candidate_vmm_2" 81920 (by decide)) (by decide) (fit "candidate_vto_copy_18" 65536 (by decide))⟩
  have frame27 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_18" ∨ 65536≤off → s27.mem x off=s26.mem x off :=
    frameCandidate27 primitive 65536 s26
  have words27 : MemoryAs s27 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) := stageWordsCandidate27 primitive 65536 s26 (by decide) words26
  have keep_candidate_vmm_1_27 : MemoryAs s27 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame27 (by decide) keep_candidate_vmm_1_26
  have keep_candidate_vto_copy_4_27 : MemoryAs s27 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame27 (by decide) keep_candidate_vto_copy_4_26
  have keep_candidate_vto_copy_5_27 : MemoryAs s27 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame27 (by decide) keep_candidate_vto_copy_5_26
  have keep_candidate_vto_copy_6_27 : MemoryAs s27 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame27 (by decide) keep_candidate_vto_copy_6_26
  have keep_candidate_vmm_2_27 : MemoryAs s27 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame27 (by decide) words26
  let pack28 := runCandidate28 primitive 65536 s27
  let s28 := pack28.val
  have trace28 : Trace (model primitive) b candidate28.surfaceBody s27 s28 := by
    rw [←widthCandidate28_exact]
    exact ⟨pack28.property, safeCandidate28 primitive 65536 s27 b (fit "candidate_vto_copy_18" 65536 (by decide)) (by decide) (fit "candidate_vpow_2" 65536 (by decide))⟩
  have frame28 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vpow_2" ∨ 65536≤off → s28.mem x off=s27.mem x off :=
    frameCandidate28 primitive 65536 s27
  have words28 : MemoryAs s28 "candidate_vpow_2" 65536 (fun _ => fp square32) := stageWordsCandidate28 primitive 65536 s27 (by decide) words27
  have keep_candidate_vmm_1_28 : MemoryAs s28 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame28 (by decide) keep_candidate_vmm_1_27
  have keep_candidate_vto_copy_4_28 : MemoryAs s28 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame28 (by decide) keep_candidate_vto_copy_4_27
  have keep_candidate_vto_copy_5_28 : MemoryAs s28 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame28 (by decide) keep_candidate_vto_copy_5_27
  have keep_candidate_vto_copy_6_28 : MemoryAs s28 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame28 (by decide) keep_candidate_vto_copy_6_27
  have keep_candidate_vmm_2_28 : MemoryAs s28 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame28 (by decide) keep_candidate_vmm_2_27
  have keep_candidate_vto_copy_18_28 : MemoryAs s28 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame28 (by decide) words27
  let pack29 := runCandidate29 primitive 256 s28
  let s29 := pack29.val
  have trace29 : Trace (model primitive) b candidate29.surfaceBody s28 s29 := by
    rw [←widthCandidate29_exact]
    exact ⟨pack29.property, safeCandidate29 primitive 256 s28 b (fit "candidate_vpow_2" 65536 (by decide)) (by decide) (fit "candidate_vmean_1" 256 (by decide))⟩
  have frame29 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmean_1" ∨ 256≤off → s29.mem x off=s28.mem x off :=
    frameCandidate29 primitive 256 s28
  have words29 : MemoryAs s29 "candidate_vmean_1" 256 (fun _ => fp square32) := stageWordsCandidate29 primitive 256 s28 (by decide) words28
  have keep_candidate_vmm_1_29 : MemoryAs s29 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame29 (by decide) keep_candidate_vmm_1_28
  have keep_candidate_vto_copy_4_29 : MemoryAs s29 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame29 (by decide) keep_candidate_vto_copy_4_28
  have keep_candidate_vto_copy_5_29 : MemoryAs s29 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame29 (by decide) keep_candidate_vto_copy_5_28
  have keep_candidate_vto_copy_6_29 : MemoryAs s29 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame29 (by decide) keep_candidate_vto_copy_6_28
  have keep_candidate_vmm_2_29 : MemoryAs s29 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame29 (by decide) keep_candidate_vmm_2_28
  have keep_candidate_vto_copy_18_29 : MemoryAs s29 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame29 (by decide) keep_candidate_vto_copy_18_28
  let pack30 := runCandidate30 primitive 256 s29
  let s30 := pack30.val
  have trace30 : Trace (model primitive) b candidate30.surfaceBody s29 s30 := by
    rw [←widthCandidate30_exact]
    exact ⟨pack30.property, safeCandidate30 primitive 256 s29 b (fit "candidate_vmean_1" 256 (by decide)) (by decide) (fit "candidate_vadd_3" 256 (by decide))⟩
  have frame30 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_3" ∨ 256≤off → s30.mem x off=s29.mem x off :=
    frameCandidate30 primitive 256 s29
  have words30 : MemoryAs s30 "candidate_vadd_3" 256 (fun _ => fp square32) := stageWordsCandidate30 primitive 256 s29 (by decide) words29
  have keep_candidate_vmm_1_30 : MemoryAs s30 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame30 (by decide) keep_candidate_vmm_1_29
  have keep_candidate_vto_copy_4_30 : MemoryAs s30 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame30 (by decide) keep_candidate_vto_copy_4_29
  have keep_candidate_vto_copy_5_30 : MemoryAs s30 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame30 (by decide) keep_candidate_vto_copy_5_29
  have keep_candidate_vto_copy_6_30 : MemoryAs s30 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame30 (by decide) keep_candidate_vto_copy_6_29
  have keep_candidate_vmm_2_30 : MemoryAs s30 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame30 (by decide) keep_candidate_vmm_2_29
  have keep_candidate_vto_copy_18_30 : MemoryAs s30 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame30 (by decide) keep_candidate_vto_copy_18_29
  let pack31 := runCandidate31 primitive 256 s30
  let s31 := pack31.val
  have trace31 : Trace (model primitive) b candidate31.surfaceBody s30 s31 := by
    rw [←widthCandidate31_exact]
    exact ⟨pack31.property, safeCandidate31 primitive 256 s30 b (fit "candidate_vadd_3" 256 (by decide)) (by decide) (fit "candidate_vrsqrt_1" 256 (by decide))⟩
  have frame31 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vrsqrt_1" ∨ 256≤off → s31.mem x off=s30.mem x off :=
    frameCandidate31 primitive 256 s30
  have words31 : MemoryAs s31 "candidate_vrsqrt_1" 256 (fun _ => fp inverse16) := stageWordsCandidate31 primitive 256 s30 (by decide) words30
  have keep_candidate_vmm_1_31 : MemoryAs s31 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame31 (by decide) keep_candidate_vmm_1_30
  have keep_candidate_vto_copy_4_31 : MemoryAs s31 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame31 (by decide) keep_candidate_vto_copy_4_30
  have keep_candidate_vto_copy_5_31 : MemoryAs s31 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame31 (by decide) keep_candidate_vto_copy_5_30
  have keep_candidate_vto_copy_6_31 : MemoryAs s31 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame31 (by decide) keep_candidate_vto_copy_6_30
  have keep_candidate_vmm_2_31 : MemoryAs s31 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame31 (by decide) keep_candidate_vmm_2_30
  have keep_candidate_vto_copy_18_31 : MemoryAs s31 "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32) :=
    memory_preserve frame31 (by decide) keep_candidate_vto_copy_18_30
  let pack32 := runCandidate32 primitive 65536 s31
  let s32 := pack32.val
  have trace32 : Trace (model primitive) b candidate32.surfaceBody s31 s32 := by
    rw [←widthCandidate32_exact]
    exact ⟨pack32.property, safeCandidate32 primitive 65536 s31 b (fit "candidate_vto_copy_18" 65536 (by decide)) (fit "candidate_vrsqrt_1" 256 (by decide)) (by decide) (fit "candidate_vmul_9" 65536 (by decide))⟩
  have frame32 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_9" ∨ 65536≤off → s32.mem x off=s31.mem x off :=
    frameCandidate32 primitive 65536 s31
  have words32 : MemoryAs s32 "candidate_vmul_9" 65536 (fun _ => fp one32) := stageWordsCandidate32 primitive 65536 s31 (by decide) keep_candidate_vto_copy_18_31 words31
  have keep_candidate_vmm_1_32 : MemoryAs s32 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame32 (by decide) keep_candidate_vmm_1_31
  have keep_candidate_vto_copy_4_32 : MemoryAs s32 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame32 (by decide) keep_candidate_vto_copy_4_31
  have keep_candidate_vto_copy_5_32 : MemoryAs s32 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame32 (by decide) keep_candidate_vto_copy_5_31
  have keep_candidate_vto_copy_6_32 : MemoryAs s32 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame32 (by decide) keep_candidate_vto_copy_6_31
  have keep_candidate_vmm_2_32 : MemoryAs s32 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame32 (by decide) keep_candidate_vmm_2_31
  let pack33 := runCandidate33 primitive 65536 s32
  let s33 := pack33.val
  have trace33 : Trace (model primitive) b candidate33.surfaceBody s32 s33 := by
    rw [←widthCandidate33_exact]
    exact ⟨pack33.property, safeCandidate33 primitive 65536 s32 b (fit "candidate_vto_copy_4" 256 (by decide)) (fit "candidate_vmul_9" 65536 (by decide)) (by decide) (fit "candidate_vmul_10" 65536 (by decide))⟩
  have frame33 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_10" ∨ 65536≤off → s33.mem x off=s32.mem x off :=
    frameCandidate33 primitive 65536 s32
  have words33 : MemoryAs s33 "candidate_vmul_10" 65536 (fun _ => fp one32) := stageWordsCandidate33 primitive 65536 s32 (by decide) keep_candidate_vto_copy_4_32 words32
  have keep_candidate_vmm_1_33 : MemoryAs s33 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame33 (by decide) keep_candidate_vmm_1_32
  have keep_candidate_vto_copy_5_33 : MemoryAs s33 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame33 (by decide) keep_candidate_vto_copy_5_32
  have keep_candidate_vto_copy_6_33 : MemoryAs s33 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame33 (by decide) keep_candidate_vto_copy_6_32
  have keep_candidate_vmm_2_33 : MemoryAs s33 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame33 (by decide) keep_candidate_vmm_2_32
  let pack34 := runCandidate34 primitive 65536 s33
  let s34 := pack34.val
  have trace34 : Trace (model primitive) b candidate34.surfaceBody s33 s34 := by
    rw [←widthCandidate34_exact]
    exact ⟨pack34.property, safeCandidate34 primitive 65536 s33 b (fit "candidate_vmul_10" 65536 (by decide)) (by decide) (fit "candidate_vto_copy_19" 65536 (by decide))⟩
  have frame34 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_19" ∨ 65536≤off → s34.mem x off=s33.mem x off :=
    frameCandidate34 primitive 65536 s33
  have words34 : MemoryAs s34 "candidate_vto_copy_19" 65536 (fun _ => bf one16) := stageWordsCandidate34 primitive 65536 s33 (by decide) words33
  have keep_candidate_vmm_1_34 : MemoryAs s34 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame34 (by decide) keep_candidate_vmm_1_33
  have keep_candidate_vto_copy_5_34 : MemoryAs s34 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame34 (by decide) keep_candidate_vto_copy_5_33
  have keep_candidate_vto_copy_6_34 : MemoryAs s34 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame34 (by decide) keep_candidate_vto_copy_6_33
  have keep_candidate_vmm_2_34 : MemoryAs s34 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame34 (by decide) keep_candidate_vmm_2_33
  refine ⟨s34,⟨trace26.concat (trace27.concat (trace28.concat (trace29.concat (trace30.concat (trace31.concat (trace32.concat (trace33.concat (trace34)))))))),keep_candidate_vmm_1_34,keep_candidate_vmm_2_34,words34,keep_candidate_vto_copy_5_34,keep_candidate_vto_copy_6_34⟩,?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk3_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s34.mem r i = s33.mem r i := frame34 r i (Or.inl (other "candidate_vto_copy_19" (by decide)))
    _ = s32.mem r i := frame33 r i (Or.inl (other "candidate_vmul_10" (by decide)))
    _ = s31.mem r i := frame32 r i (Or.inl (other "candidate_vmul_9" (by decide)))
    _ = s30.mem r i := frame31 r i (Or.inl (other "candidate_vrsqrt_1" (by decide)))
    _ = s29.mem r i := frame30 r i (Or.inl (other "candidate_vadd_3" (by decide)))
    _ = s28.mem r i := frame29 r i (Or.inl (other "candidate_vmean_1" (by decide)))
    _ = s27.mem r i := frame28 r i (Or.inl (other "candidate_vpow_2" (by decide)))
    _ = s26.mem r i := frame27 r i (Or.inl (other "candidate_vto_copy_18" (by decide)))
    _ = s.mem r i := frame26 r i (Or.inl (other "candidate_vmm_2" (by decide)))

theorem candidate_chunk3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_3 : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (mem_candidate_vto_copy_4 : MemoryAs s "candidate_vto_copy_4" 256 (fun i => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate26.surfaceBody ++
      candidate27.surfaceBody ++
      candidate28.surfaceBody ++
      candidate29.surfaceBody ++
      candidate30.surfaceBody ++
      candidate31.surfaceBody ++
      candidate32.surfaceBody ++
      candidate33.surfaceBody ++
      candidate34.surfaceBody) s t ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  have covered : candidate_chunk3_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ candidate_chunk3_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := candidate_chunk3_with_frame rest b cap s
    mem_candidate_vmm_1 mem_candidate_vto_copy_3 mem_candidate_vto_copy_4 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6 mem_input0
  exact ⟨t,result⟩

#axiomsClean candidate_chunk3_with_frame

#axiomsClean candidate_chunk3

end
end VeriTile.Triton.FP.NonAbsorbWideScore
