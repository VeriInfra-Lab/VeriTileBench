import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate50MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate51HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate52HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate53HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate54HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate59ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate60ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate64HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate65HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate66ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate67ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate68ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate69ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate70ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate71ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate74OutputStep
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
attribute [local irreducible]
  candidate49 candidate50 candidate51 candidate52 candidate53 candidate54
  candidate55 candidate56 candidate57 candidate58 candidate59 candidate60
  candidate64 candidate65 candidate66 candidate67 candidate68 candidate69
  candidate70 candidate71
attribute [local irreducible]
  runCandidate51 runCandidate52 runCandidate53 runCandidate54 runCandidate56 runCandidate57
  runCandidate58 runCandidate59 runCandidate60 runCandidate64 runCandidate65 runCandidate67
  runCandidate68 runCandidate69 runCandidate70 runCandidate71



def candidateScoreHeadsPorts : List (RegionName × Nat) :=
  [("candidate_vbmm", 262144), ("candidate_vbmm_1", 262144), ("candidate_vcat", 131072), ("candidate_vcat_1", 16384),
   ("candidate_vcat_2", 393216), ("candidate_vcat_3", 393216), ("candidate_vmm_1", 393216), ("candidate_vto_copy_19", 65536),
   ("candidate_vto_copy_20", 196608), ("candidate_vto_copy_21", 196608), ("candidate_vto_copy_5", 524288)]

def candidateScoreHeadsWrites : List RegionName :=
  ["candidate_vbmm", "candidate_vbmm_1", "candidate_vcat_2", "candidate_vcat_3", "candidate_vto_copy_20", "candidate_vto_copy_21"]

private theorem executeCandidate51At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 393216)
    (keep_candidate_vmm_1_50 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_candidate_vcat_50 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate51 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_2" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_2" rows (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  let t := runCandidate51 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate51 primitive rows s b (fit "candidate_vmm_1" 393216 (by decide)) (fit "candidate_vcat" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vcat_2" 393216 (by decide)))⟩,
    frameCandidate51 primitive rows s, stageWordsCandidate51 primitive rows s rowsFit keep_candidate_vmm_1_50 keep_candidate_vcat_50⟩

private theorem executeCandidate51Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_1_50 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_candidate_vcat_50 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate51.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_2" ∨ 393216 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  rw [← widthCandidate51_exact]
  exact executeCandidate51At primitive b fit s 393216 (Nat.le_refl _) keep_candidate_vmm_1_50 keep_candidate_vcat_50

private theorem executeCandidate52At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 393216)
    (keep_candidate_vbmm_51 : MemoryAs s "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))))
    (keep_candidate_vcat_1_51 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate52 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_3" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_3" rows (fun a=>bf (headLane Bool.false (decide (a%192=0)))) := by
  let t := runCandidate52 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate52 primitive rows s b (fit "candidate_vbmm" 262144 (by decide)) (fit "candidate_vcat_1" 16384 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vcat_3" 393216 (by decide)))⟩,
    frameCandidate52 primitive rows s, stageWordsCandidate52 primitive rows s rowsFit keep_candidate_vbmm_51 keep_candidate_vcat_1_51⟩

private theorem executeCandidate52Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word)
    (keep_candidate_vbmm_51 : MemoryAs s "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))))
    (keep_candidate_vcat_1_51 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate52.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_3" ∨ 393216 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) := by
  rw [← widthCandidate52_exact]
  exact executeCandidate52At primitive b fit s 393216 (Nat.le_refl _) keep_candidate_vbmm_51 keep_candidate_vcat_1_51

private theorem executeCandidate53At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (keep_candidate_vcat_2_52 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate53 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_20" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_20" rows (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) := by
  let t := runCandidate53 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate53 primitive rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vto_copy_20" 196608 (by decide)))⟩,
    frameCandidate53 primitive rows s, stageWordsCandidate53 primitive rows s rowsFit keep_candidate_vcat_2_52⟩

private theorem executeCandidate53Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word)
    (keep_candidate_vcat_2_52 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate53.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_20" ∨ 196608 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_20" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) := by
  rw [← widthCandidate53_exact]
  exact executeCandidate53At primitive b fit s 196608 (Nat.le_refl _) keep_candidate_vcat_2_52

private theorem executeCandidate54At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (keep_candidate_vcat_3_53 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate54 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_21" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_21" rows (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) := by
  let t := runCandidate54 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate54 primitive rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vto_copy_21" 196608 (by decide)))⟩,
    frameCandidate54 primitive rows s, stageWordsCandidate54 primitive rows s rowsFit keep_candidate_vcat_3_53⟩

private theorem executeCandidate54Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r)
    (s : State Word)
    (keep_candidate_vcat_3_53 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate54.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_21" ∨ 196608 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_21" 196608 (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) := by
  rw [← widthCandidate54_exact]
  exact executeCandidate54At primitive b fit s 196608 (Nat.le_refl _) keep_candidate_vcat_3_53

theorem candidateScoreHeads (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ b r) (s : State Word)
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
      MemoryAs t "candidate_vbmm_1" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_20" 196608 (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_21" 196608 (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidateScoreHeadsWrites → t.mem r i = s.mem r i := by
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
  obtain ⟨s51, trace51, frame51, words51⟩ :=
    executeCandidate51Exact primitive b fit s50 keep_candidate_vmm_1_50 keep_candidate_vcat_50
  have keep_candidate_vcat_1_51 : MemoryAs s51 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame51 (by decide) keep_candidate_vcat_1_50
  have keep_candidate_vto_copy_6_51 : MemoryAs s51 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame51 (by decide) keep_candidate_vto_copy_6_50
  have keep_candidate_vbmm_51 : MemoryAs s51 "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))) :=
    memory_preserve frame51 (by decide) keep_candidate_vbmm_50
  have keep_candidate_vbmm_1_51 : MemoryAs s51 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame51 (by decide) words50
  obtain ⟨s52, trace52, frame52, words52⟩ :=
    executeCandidate52Exact primitive b fit s51 keep_candidate_vbmm_51 keep_candidate_vcat_1_51
  have keep_candidate_vto_copy_6_52 : MemoryAs s52 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vto_copy_6_51
  have keep_candidate_vbmm_1_52 : MemoryAs s52 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vbmm_1_51
  have keep_candidate_vcat_2_52 : MemoryAs s52 "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame52 (by decide) words51
  obtain ⟨s53, trace53, frame53, words53⟩ :=
    executeCandidate53Exact primitive b fit s52 keep_candidate_vcat_2_52
  have keep_candidate_vto_copy_6_53 : MemoryAs s53 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vto_copy_6_52
  have keep_candidate_vbmm_1_53 : MemoryAs s53 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vbmm_1_52
  have keep_candidate_vcat_2_53 : MemoryAs s53 "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame53 (by decide) keep_candidate_vcat_2_52
  have keep_candidate_vcat_3_53 : MemoryAs s53 "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) :=
    memory_preserve frame53 (by decide) words52
  obtain ⟨s54, trace54, frame54, words54⟩ :=
    executeCandidate54Exact primitive b fit s53 keep_candidate_vcat_3_53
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
  refine ⟨s54, ((((trace49.concat trace50).concat trace51).concat trace52).concat trace53).concat trace54, keep_candidate_vbmm_1_54, keep_candidate_vcat_2_54, keep_candidate_vcat_3_54, keep_candidate_vto_copy_20_54, words54, ?_⟩
  intro r i away
  have other (name : RegionName) (known : name ∈ candidateScoreHeadsWrites) : r ≠ name :=
    fun equal => away (equal.symm ▸ known)
  calc
    s54.mem r i = s53.mem r i := frame54 r i (Or.inl (other "candidate_vto_copy_21" (by decide)))
    _ = s52.mem r i := frame53 r i (Or.inl (other "candidate_vto_copy_20" (by decide)))
    _ = s51.mem r i := frame52 r i (Or.inl (other "candidate_vcat_3" (by decide)))
    _ = s50.mem r i := frame51 r i (Or.inl (other "candidate_vcat_2" (by decide)))
    _ = s49.mem r i := frame50 r i (Or.inl (other "candidate_vbmm_1" (by decide)))
    _ = s.mem r i := frame49 r i (Or.inl (other "candidate_vbmm" (by decide)))

#axiomsClean candidateScoreHeads


def candidateFirstScorePorts : List (RegionName × Nat) :=
  [("candidate_vadd_6", 128), ("candidate_vbmm_2", 131072), ("candidate_vgt", 16384), ("candidate_vmasked_fill_2", 131072),
   ("candidate_vmul_19", 131072), ("candidate_vsub_2", 128), ("candidate_vto_copy_20", 196608), ("candidate_vto_copy_21", 196608)]

def candidateFirstScoreWrites : List RegionName :=
  ["candidate_vbmm_2", "candidate_vmul_19", "candidate_vadd_6", "candidate_vsub_2", "candidate_vgt", "candidate_vmasked_fill_2"]

private theorem executeCandidate56At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model primitive) b (widthCandidate56 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_19" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_19" rows (fun a=>fp scaledScore) := by
  let t := runCandidate56 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate56 primitive rows s b (fit "candidate_vbmm_2" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_19" 131072 (by decide)))⟩,
    frameCandidate56 primitive rows s, stageWordsCandidate56 primitive rows s rowsFit words55⟩

private theorem executeCandidate56Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model primitive) b candidate56.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_19" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledScore) := by
  rw [← widthCandidate56_exact]
  exact executeCandidate56At primitive b fit s 131072 (Nat.le_refl _) words55

private theorem executeCandidate57At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128) :
    ∃ t, Trace (model primitive) b (widthCandidate57 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_6" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_6" rows (fun a=>signed ((a : Int)+128)) := by
  let t := runCandidate57 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate57 primitive rows s b rowsFit (rowsFit.trans (fit "candidate_vadd_6" 128 (by decide)))⟩,
    frameCandidate57 primitive rows s, stageWordsCandidate57 primitive rows s rowsFit⟩

private theorem executeCandidate57Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) :
    ∃ t, Trace (model primitive) b candidate57.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_6" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)) := by
  rw [← widthCandidate57_exact]
  exact executeCandidate57At primitive b fit s 128 (Nat.le_refl _)

private theorem executeCandidate58At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b (widthCandidate58 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_2" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_2" rows (fun a=>signed (a : Int)) := by
  let t := runCandidate58 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate58 primitive rows s b (fit "candidate_vadd_6" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vsub_2" 128 (by decide)))⟩,
    frameCandidate58 primitive rows s, stageWordsCandidate58 primitive rows s rowsFit words57⟩

private theorem executeCandidate58Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b candidate58.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_2" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_2" 128 (fun a=>signed (a : Int)) := by
  rw [← widthCandidate58_exact]
  exact executeCandidate58At primitive b fit s 128 (Nat.le_refl _) words57

private theorem executeCandidate59At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b (widthCandidate59 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt" rows (fun a=>predicate (causalOff a)) := by
  let t := runCandidate59 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate59 primitive rows s b (fit "candidate_vsub_2" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vgt" 16384 (by decide)))⟩,
    frameCandidate59 primitive rows s, stageWordsCandidate59 primitive rows s rowsFit words58⟩

private theorem executeCandidate59Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b candidate59.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt" ∨ 16384 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt" 16384 (fun a=>predicate (causalOff a)) := by
  rw [← widthCandidate59_exact]
  exact executeCandidate59At primitive b fit s 16384 (Nat.le_refl _) words58

private theorem executeCandidate60At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b (widthCandidate60 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_2" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_2" rows (fun a=>fp (newCausalWord a)) := by
  let t := runCandidate60 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate60 primitive rows s b (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul_19" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmasked_fill_2" 131072 (by decide)))⟩,
    frameCandidate60 primitive rows s, stageWordsCandidate60 primitive rows s rowsFit words59 keep_candidate_vmul_19_59⟩

private theorem executeCandidate60Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r)
    (s : State Word)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b candidate60.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_2" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalWord a)) := by
  rw [← widthCandidate60_exact]
  exact executeCandidate60At primitive b fit s 131072 (Nat.le_refl _) words59 keep_candidate_vmul_19_59

theorem candidateFirstScore (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ b r) (s : State Word)
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_20" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_21" 196608 (fun a=>fp (headLane32 Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate55.surfaceBody ++
      candidate56.surfaceBody ++
      candidate57.surfaceBody ++
      candidate58.surfaceBody ++
      candidate59.surfaceBody ++
      candidate60.surfaceBody) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidateFirstScoreWrites → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s55, trace55, frame55, words55⟩ := runScoreCandidate55 primitive b s mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 (fit "candidate_vto_copy_20" 196608 (by decide)) (fit "candidate_vto_copy_21" 196608 (by decide)) (fit "candidate_vbmm_2" 131072 (by decide))
  obtain ⟨s56, trace56, frame56, words56⟩ :=
    executeCandidate56Exact primitive b fit s55 words55
  obtain ⟨s57, trace57, frame57, words57⟩ :=
    executeCandidate57Exact primitive b fit s56
  have keep_candidate_vmul_19_57 : MemoryAs s57 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame57 (by decide) words56
  obtain ⟨s58, trace58, frame58, words58⟩ :=
    executeCandidate58Exact primitive b fit s57 words57
  have keep_candidate_vmul_19_58 : MemoryAs s58 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame58 (by decide) keep_candidate_vmul_19_57
  obtain ⟨s59, trace59, frame59, words59⟩ :=
    executeCandidate59Exact primitive b fit s58 words58
  have keep_candidate_vmul_19_59 : MemoryAs s59 "candidate_vmul_19" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame59 (by decide) keep_candidate_vmul_19_58
  obtain ⟨s60, trace60, frame60, words60⟩ :=
    executeCandidate60Exact primitive b fit s59 words59 keep_candidate_vmul_19_59
  refine ⟨s60, ((((trace55.concat trace56).concat trace57).concat trace58).concat trace59).concat trace60, words60, ?_⟩
  intro r i away
  have other (name : RegionName) (known : name ∈ candidateFirstScoreWrites) : r ≠ name :=
    fun equal => away (equal.symm ▸ known)
  calc
    s60.mem r i = s59.mem r i := frame60 r i (Or.inl (other "candidate_vmasked_fill_2" (by decide)))
    _ = s58.mem r i := frame59 r i (Or.inl (other "candidate_vgt" (by decide)))
    _ = s57.mem r i := frame58 r i (Or.inl (other "candidate_vsub_2" (by decide)))
    _ = s56.mem r i := frame57 r i (Or.inl (other "candidate_vadd_6" (by decide)))
    _ = s55.mem r i := frame56 r i (Or.inl (other "candidate_vmul_19" (by decide)))
    _ = s.mem r i := frame55 r i (Or.inl (other "candidate_vbmm_2" (by decide)))

#axiomsClean candidateFirstScore


def candidateSecondHeadDotPorts : List (RegionName × Nat) :=
  [("candidate_vbmm_4", 131072), ("candidate_vcat_2", 393216), ("candidate_vcat_3", 393216), ("candidate_vto_copy_23", 196608),
   ("candidate_vto_copy_24", 196608)]

def candidateSecondHeadDotWrites : List RegionName :=
  ["candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vbmm_4"]

private theorem executeCandidate64At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate64 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_23" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) := by
  let t := runCandidate64 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate64 primitive rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vto_copy_23" 196608 (by decide)))⟩,
    frameCandidate64 primitive rows s, stageWordsCandidate64 primitive rows s rowsFit mem_candidate_vcat_2⟩

private theorem executeCandidate64Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ b r)
    (s : State Word)
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate64.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_23" ∨ 196608 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_23" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) := by
  rw [← widthCandidate64_exact]
  exact executeCandidate64At primitive b fit s 196608 (Nat.le_refl _) mem_candidate_vcat_2

private theorem executeCandidate65At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (keep_candidate_vcat_3_64 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate65 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_24" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_24" rows (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) := by
  let t := runCandidate65 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate65 primitive rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vto_copy_24" 196608 (by decide)))⟩,
    frameCandidate65 primitive rows s, stageWordsCandidate65 primitive rows s rowsFit keep_candidate_vcat_3_64⟩

private theorem executeCandidate65Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ b r)
    (s : State Word)
    (keep_candidate_vcat_3_64 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate65.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vto_copy_24" ∨ 196608 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vto_copy_24" 196608 (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) := by
  rw [← widthCandidate65_exact]
  exact executeCandidate65At primitive b fit s 196608 (Nat.le_refl _) keep_candidate_vcat_3_64

theorem candidateSecondHeadDot (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ b r) (s : State Word)
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate64.surfaceBody ++
      candidate65.surfaceBody ++
      candidate66.surfaceBody) s t ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidateSecondHeadDotWrites → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s64, trace64, frame64, words64⟩ :=
    executeCandidate64Exact primitive b fit s mem_candidate_vcat_2
  have keep_candidate_vcat_3_64 : MemoryAs s64 "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) :=
    memory_preserve frame64 (by decide) mem_candidate_vcat_3
  obtain ⟨s65, trace65, frame65, words65⟩ :=
    executeCandidate65Exact primitive b fit s64 keep_candidate_vcat_3_64
  have keep_candidate_vto_copy_23_65 : MemoryAs s65 "candidate_vto_copy_23" 196608 (fun a=>fp (headLane32 Bool.true (decide (a%192=0)))) :=
    memory_preserve frame65 (by decide) words64
  obtain ⟨s66, trace66, frame66, words66⟩ := runScoreCandidate66 primitive b s65 keep_candidate_vto_copy_23_65 words65 (fit "candidate_vto_copy_23" 196608 (by decide)) (fit "candidate_vto_copy_24" 196608 (by decide)) (fit "candidate_vbmm_4" 131072 (by decide))
  refine ⟨s66, (trace64.concat trace65).concat trace66, words66, ?_⟩
  intro r i away
  have other (name : RegionName) (known : name ∈ candidateSecondHeadDotWrites) : r ≠ name :=
    fun equal => away (equal.symm ▸ known)
  calc
    s66.mem r i = s65.mem r i := frame66 r i (Or.inl (other "candidate_vbmm_4" (by decide)))
    _ = s64.mem r i := frame65 r i (Or.inl (other "candidate_vto_copy_24" (by decide)))
    _ = s.mem r i := frame64 r i (Or.inl (other "candidate_vto_copy_23" (by decide)))

#axiomsClean candidateSecondHeadDot


def candidateSecondScorePorts : List (RegionName × Nat) :=
  [("candidate_vadd_7", 128), ("candidate_vbmm_4", 131072), ("candidate_vgt_1", 16384), ("candidate_vmasked_fill_3", 131072),
   ("candidate_vmul_20", 131072), ("candidate_vsub_3", 128)]

def candidateSecondScoreWrites : List RegionName :=
  ["candidate_vmul_20", "candidate_vadd_7", "candidate_vsub_3", "candidate_vgt_1", "candidate_vmasked_fill_3"]

private theorem executeCandidate67At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord)) :
    ∃ t, Trace (model primitive) b (widthCandidate67 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_20" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_20" rows (fun a=>fp scaledScore) := by
  let t := runCandidate67 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate67 primitive rows s b (fit "candidate_vbmm_4" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_20" 131072 (by decide)))⟩,
    frameCandidate67 primitive rows s, stageWordsCandidate67 primitive rows s rowsFit mem_candidate_vbmm_4⟩

private theorem executeCandidate67Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word)
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord)) :
    ∃ t, Trace (model primitive) b candidate67.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_20" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledScore) := by
  rw [← widthCandidate67_exact]
  exact executeCandidate67At primitive b fit s 131072 (Nat.le_refl _) mem_candidate_vbmm_4

private theorem executeCandidate68At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128) :
    ∃ t, Trace (model primitive) b (widthCandidate68 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_7" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_7" rows (fun a=>signed ((a : Int)+128)) := by
  let t := runCandidate68 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate68 primitive rows s b rowsFit (rowsFit.trans (fit "candidate_vadd_7" 128 (by decide)))⟩,
    frameCandidate68 primitive rows s, stageWordsCandidate68 primitive rows s rowsFit⟩

private theorem executeCandidate68Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) :
    ∃ t, Trace (model primitive) b candidate68.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_7" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)) := by
  rw [← widthCandidate68_exact]
  exact executeCandidate68At primitive b fit s 128 (Nat.le_refl _)

private theorem executeCandidate69At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
    (words68 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b (widthCandidate69 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_3" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_3" rows (fun a=>signed (a : Int)) := by
  let t := runCandidate69 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate69 primitive rows s b (fit "candidate_vadd_7" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vsub_3" 128 (by decide)))⟩,
    frameCandidate69 primitive rows s, stageWordsCandidate69 primitive rows s rowsFit words68⟩

private theorem executeCandidate69Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word)
    (words68 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model primitive) b candidate69.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_3" ∨ 128 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_3" 128 (fun a=>signed (a : Int)) := by
  rw [← widthCandidate69_exact]
  exact executeCandidate69At primitive b fit s 128 (Nat.le_refl _) words68

private theorem executeCandidate70At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (words69 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b (widthCandidate70 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt_1" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) := by
  let t := runCandidate70 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate70 primitive rows s b (fit "candidate_vsub_3" 128 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vgt_1" 16384 (by decide)))⟩,
    frameCandidate70 primitive rows s, stageWordsCandidate70 primitive rows s rowsFit words69⟩

private theorem executeCandidate70Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word)
    (words69 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model primitive) b candidate70.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vgt_1" ∨ 16384 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)) := by
  rw [← widthCandidate70_exact]
  exact executeCandidate70At primitive b fit s 16384 (Nat.le_refl _) words69

private theorem executeCandidate71At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (words70 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_20_70 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b (widthCandidate71 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_3" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalWord a)) := by
  let t := runCandidate71 primitive rows s
  exact ⟨t.val, ⟨t.property, safeCandidate71 primitive rows s b (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_20" 131072 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmasked_fill_3" 131072 (by decide)))⟩,
    frameCandidate71 primitive rows s, stageWordsCandidate71 primitive rows s rowsFit words70 keep_candidate_vmul_20_70⟩

private theorem executeCandidate71Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r)
    (s : State Word)
    (words70 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vmul_20_70 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model primitive) b candidate71.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmasked_fill_3" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalWord a)) := by
  rw [← widthCandidate71_exact]
  exact executeCandidate71At primitive b fit s 131072 (Nat.le_refl _) words70 keep_candidate_vmul_20_70

theorem candidateSecondScore (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ b r) (s : State Word)
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate67.surfaceBody ++
      candidate68.surfaceBody ++
      candidate69.surfaceBody ++
      candidate70.surfaceBody ++
      candidate71.surfaceBody) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidateSecondScoreWrites → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s67, trace67, frame67, words67⟩ :=
    executeCandidate67Exact primitive b fit s mem_candidate_vbmm_4
  obtain ⟨s68, trace68, frame68, words68⟩ :=
    executeCandidate68Exact primitive b fit s67
  have keep_candidate_vmul_20_68 : MemoryAs s68 "candidate_vmul_20" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame68 (by decide) words67
  obtain ⟨s69, trace69, frame69, words69⟩ :=
    executeCandidate69Exact primitive b fit s68 words68
  have keep_candidate_vmul_20_69 : MemoryAs s69 "candidate_vmul_20" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame69 (by decide) keep_candidate_vmul_20_68
  obtain ⟨s70, trace70, frame70, words70⟩ :=
    executeCandidate70Exact primitive b fit s69 words69
  have keep_candidate_vmul_20_70 : MemoryAs s70 "candidate_vmul_20" 131072 (fun a=>fp scaledScore) :=
    memory_preserve frame70 (by decide) keep_candidate_vmul_20_69
  obtain ⟨s71, trace71, frame71, words71⟩ :=
    executeCandidate71Exact primitive b fit s70 words70 keep_candidate_vmul_20_70
  refine ⟨s71, (((trace67.concat trace68).concat trace69).concat trace70).concat trace71, words71, ?_⟩
  intro r i away
  have other (name : RegionName) (known : name ∈ candidateSecondScoreWrites) : r ≠ name :=
    fun equal => away (equal.symm ▸ known)
  calc
    s71.mem r i = s70.mem r i := frame71 r i (Or.inl (other "candidate_vmasked_fill_3" (by decide)))
    _ = s69.mem r i := frame70 r i (Or.inl (other "candidate_vgt_1" (by decide)))
    _ = s68.mem r i := frame69 r i (Or.inl (other "candidate_vsub_3" (by decide)))
    _ = s67.mem r i := frame68 r i (Or.inl (other "candidate_vadd_7" (by decide)))
    _ = s.mem r i := frame67 r i (Or.inl (other "candidate_vmul_20" (by decide)))

#axiomsClean candidateSecondScore


end
end VeriTile.Triton.FP.NonAbsorbWideScore
