import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate50MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate51HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate52HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate53HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate54HeadConcat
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

attribute [local irreducible] runCandidate51 model ComputeKernel.surfaceBody in
private theorem phase51_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vmm_1" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (input2 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (rows : Nat) (rowsFit : rows ≤ 393216) :
    ∃ t, Trace (model M) b (widthCandidate51 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_2" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_2" rows (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) := by
  let t := runCandidate51 M rows s
  have out : rows ≤ b "candidate_vcat_2" := rowsFit.trans (fit "candidate_vcat_2" 393216 (by decide))
  have ran : Trace (model M) b (widthCandidate51 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate51 M rows s b (fit "candidate_vmm_1" 393216 (by decide)) (fit "candidate_vcat" 131072 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate51 M rows s, stageWordsCandidate51 M rows s rowsFit input1 input2⟩

private theorem phase51 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vmm_1" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (input2 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) b candidate51.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_2" ∨ 393216 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase51_at M b fit s input1 input2 393216 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate51_exact) ran, frame, words⟩

#axiomsClean phase51

attribute [local irreducible] runCandidate52 model ComputeKernel.surfaceBody in
private theorem phase52_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vbmm" 262144 (fun a => bf (headLane Bool.false (decide (a % 128 = 0)))))
    (input2 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (rows : Nat) (rowsFit : rows ≤ 393216) :
    ∃ t, Trace (model M) b (widthCandidate52 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_3" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_3" rows (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  let t := runCandidate52 M rows s
  have out : rows ≤ b "candidate_vcat_3" := rowsFit.trans (fit "candidate_vcat_3" 393216 (by decide))
  have ran : Trace (model M) b (widthCandidate52 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate52 M rows s b (fit "candidate_vbmm" 262144 (by decide)) (fit "candidate_vcat_1" 16384 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate52 M rows s, stageWordsCandidate52 M rows s rowsFit input1 input2⟩

private theorem phase52 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vbmm" 262144 (fun a => bf (headLane Bool.false (decide (a % 128 = 0)))))
    (input2 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) b candidate52.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_3" ∨ 393216 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase52_at M b fit s input1 input2 393216 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate52_exact) ran, frame, words⟩

#axiomsClean phase52

attribute [local irreducible] runCandidate53 model ComputeKernel.surfaceBody in
private theorem phase53_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (rows : Nat) (rowsFit : rows ≤ 196608) :
    ∃ t, Trace (model M) b (widthCandidate53 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_20" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_20" rows (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  let t := runCandidate53 M rows s
  have out : rows ≤ b "candidate_vto_copy_20" := rowsFit.trans (fit "candidate_vto_copy_20" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate53 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate53 M rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate53 M rows s, stageWordsCandidate53 M rows s rowsFit input1⟩

private theorem phase53 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate53.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_20" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_20" 196608 (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase53_at M b fit s input1 196608 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate53_exact) ran, frame, words⟩

#axiomsClean phase53

attribute [local irreducible] runCandidate54 model ComputeKernel.surfaceBody in
private theorem phase54_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))))
    (rows : Nat) (rowsFit : rows ≤ 196608) :
    ∃ t, Trace (model M) b (widthCandidate54 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_21" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_21" rows (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  let t := runCandidate54 M rows s
  have out : rows ≤ b "candidate_vto_copy_21" := rowsFit.trans (fit "candidate_vto_copy_21" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate54 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate54 M rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate54 M rows s, stageWordsCandidate54 M rows s rowsFit input1⟩

private theorem phase54 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate54.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_21" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_21" 196608 (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase54_at M b fit s input1 196608 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate54_exact) ran, frame, words⟩

#axiomsClean phase54

attribute [local irreducible] model ComputeKernel.surfaceBody
  candidate49 candidate50 candidate51 candidate52 candidate53 candidate54 in
theorem candidate_chunk5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vcat : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (mem_candidate_vcat_1 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate49.surfaceBody ++
      candidate50.surfaceBody ++
      candidate51.surfaceBody ++
      candidate52.surfaceBody ++
      candidate53.surfaceBody ++
      candidate54.surfaceBody) s t ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_20" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_21" 196608 (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  let primitive := witnessRest rest
  obtain ⟨s49, trace49, frame49, words49⟩ := executeWordsCandidate49 primitive b s mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 (fit "candidate_vto_copy_19" 65536 (by decide)) (fit "candidate_vto_copy_5" 524288 (by decide)) (fit "candidate_vbmm" 262144 (by decide))
  have keep_candidate_vcat_49 : MemoryAs s49 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vcat
  have keep_candidate_vcat_1_49 : MemoryAs s49 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vcat_1
  have keep_candidate_vmm_1_49 : MemoryAs s49 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame49 (by decide) mem_candidate_vmm_1
  have keep_candidate_vto_copy_19_49 : MemoryAs s49 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_19
  have keep_candidate_vto_copy_5_49 : MemoryAs s49 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_49 : MemoryAs s49 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s50, trace50, frame50, words50⟩ := executeWordsCandidate50 primitive b s49 keep_candidate_vto_copy_19_49 keep_candidate_vto_copy_5_49 (fit "candidate_vto_copy_19" 65536 (by decide)) (fit "candidate_vto_copy_5" 524288 (by decide)) (fit "candidate_vbmm_1" 262144 (by decide))
  have keep_candidate_vcat_50 : MemoryAs s50 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vcat_49
  have keep_candidate_vcat_1_50 : MemoryAs s50 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vcat_1_49
  have keep_candidate_vmm_1_50 : MemoryAs s50 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame50 (by decide) keep_candidate_vmm_1_49
  have keep_candidate_vto_copy_6_50 : MemoryAs s50 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vto_copy_6_49
  have keep_candidate_vbmm_50 : MemoryAs s50 "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))) :=
    memory_preserve frame50 (by decide) words49
  obtain ⟨s51, trace51, frame51, words51⟩ := phase51 primitive b fit s50 keep_candidate_vmm_1_50 keep_candidate_vcat_50
  have keep_candidate_vcat_1_51 : MemoryAs s51 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame51 (by decide) keep_candidate_vcat_1_50
  have keep_candidate_vto_copy_6_51 : MemoryAs s51 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame51 (by decide) keep_candidate_vto_copy_6_50
  have keep_candidate_vbmm_51 : MemoryAs s51 "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))) :=
    memory_preserve frame51 (by decide) keep_candidate_vbmm_50
  have keep_candidate_vbmm_1_51 : MemoryAs s51 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame51 (by decide) words50
  obtain ⟨s52, trace52, frame52, words52⟩ := phase52 primitive b fit s51 keep_candidate_vbmm_51 keep_candidate_vcat_1_51
  have keep_candidate_vto_copy_6_52 : MemoryAs s52 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vto_copy_6_51
  have keep_candidate_vbmm_1_52 : MemoryAs s52 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vbmm_1_51
  have keep_candidate_vcat_2_52 : MemoryAs s52 "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame52 (by decide) words51
  obtain ⟨s53, trace53, frame53, words53⟩ := phase53 primitive b fit s52 keep_candidate_vcat_2_52
  have keep_candidate_vto_copy_6_53 : MemoryAs s53 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vto_copy_6_52
  have keep_candidate_vbmm_1_53 : MemoryAs s53 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vbmm_1_52
  have keep_candidate_vcat_2_53 : MemoryAs s53 "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame53 (by decide) keep_candidate_vcat_2_52
  have keep_candidate_vcat_3_53 : MemoryAs s53 "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) :=
    memory_preserve frame53 (by decide) words52
  obtain ⟨s54, trace54, frame54, words54⟩ := phase54 primitive b fit s53 keep_candidate_vcat_3_53
  have keep_candidate_vto_copy_6_54 : MemoryAs s54 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame54 (by decide) keep_candidate_vto_copy_6_53
  have keep_candidate_vbmm_1_54 : MemoryAs s54 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame54 (by decide) keep_candidate_vbmm_1_53
  have keep_candidate_vcat_2_54 : MemoryAs s54 "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame54 (by decide) keep_candidate_vcat_2_53
  have keep_candidate_vcat_3_54 : MemoryAs s54 "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) :=
    memory_preserve frame54 (by decide) keep_candidate_vcat_3_53
  have keep_candidate_vto_copy_20_54 : MemoryAs s54 "candidate_vto_copy_20" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) :=
    memory_preserve frame54 (by decide) words53
  refine ⟨s54,?_,keep_candidate_vbmm_1_54,keep_candidate_vcat_2_54,keep_candidate_vcat_3_54,
    keep_candidate_vto_copy_20_54,words54,keep_candidate_vto_copy_6_54⟩
  simpa only [List.append_assoc] using
    (trace49.concat (trace50.concat (trace51.concat (trace52.concat (trace53.concat trace54)))))

#axiomsClean candidate_chunk5

end
end VeriTile.Triton.FP.NonAbsorbWideScore
