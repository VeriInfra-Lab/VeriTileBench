import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate35Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate36Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate37Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate38Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate39Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate40Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate41Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate42Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate43Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate44Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate45Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate46Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate47Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate48Words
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
  runCandidate35 runCandidate36 runCandidate37 runCandidate38 runCandidate39 runCandidate40 runCandidate41
  runCandidate42 runCandidate43 runCandidate44 runCandidate45 runCandidate46 runCandidate47 runCandidate48

def candidate_chunk4_ports : List (RegionName × Nat) :=
  [("candidate_vadd_4", 65536), ("candidate_vadd_5", 8192), ("candidate_vcat", 131072), ("candidate_vcat_1", 16384),
   ("candidate_vmm_1", 393216), ("candidate_vmm_2", 81920), ("candidate_vmul_11", 65536), ("candidate_vmul_12", 65536),
   ("candidate_vmul_13", 65536), ("candidate_vmul_14", 65536), ("candidate_vmul_15", 8192), ("candidate_vmul_16", 8192),
   ("candidate_vmul_17", 8192), ("candidate_vmul_18", 8192), ("candidate_vsub", 65536), ("candidate_vsub_1", 8192)]

def candidate_chunk4_writes : List RegionName :=
  ["candidate_vmul_11", "candidate_vmul_12", "candidate_vsub", "candidate_vmul_13", "candidate_vmul_14", "candidate_vadd_4", "candidate_vcat", "candidate_vmul_15", "candidate_vmul_16", "candidate_vsub_1", "candidate_vmul_17", "candidate_vmul_18", "candidate_vadd_5", "candidate_vcat_1"]
attribute [local irreducible]
  candidate35 candidate36 candidate37 candidate38
  candidate39 candidate40 candidate41
  candidate42 candidate43 candidate44 candidate45
  candidate46 candidate47 candidate48

private theorem executeCandidate35At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate35 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_11" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_11" rows (fun _ => bf plus16) := by
  let result := runCandidate35 primitive rows s
  let s35 := result.val
  exact ⟨s35, ⟨result.property, safeCandidate35 primitive rows s b (fit "candidate_vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_11" 65536 (by decide)))⟩,
    frameCandidate35 primitive rows s, stageWordsCandidate35 primitive rows s rowsFit mem_candidate_vmm_1⟩

private theorem executeCandidate35Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate35.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_11" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_11" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate35_exact]
  exact executeCandidate35At primitive b fit s 65536 (Nat.le_refl _) mem_candidate_vmm_1

private theorem executeCandidate36At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_candidate_vmm_1_35 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate36 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_12" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_12" rows (fun _ => bf plus16) := by
  let result := runCandidate36 primitive rows s
  let s36 := result.val
  exact ⟨s36, ⟨result.property, safeCandidate36 primitive rows s b (fit "candidate_vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_12" 65536 (by decide)))⟩,
    frameCandidate36 primitive rows s, stageWordsCandidate36 primitive rows s rowsFit keep_candidate_vmm_1_35⟩

private theorem executeCandidate36Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_1_35 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate36.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_12" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_12" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate36_exact]
  exact executeCandidate36At primitive b fit s 65536 (Nat.le_refl _) keep_candidate_vmm_1_35

private theorem executeCandidate37At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_candidate_vmul_11_36 : MemoryAs s "candidate_vmul_11" 65536 (fun _ => bf plus16))
    (words36 : MemoryAs s "candidate_vmul_12" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate37 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub" rows (fun _ => bf plus16) := by
  let result := runCandidate37 primitive rows s
  let s37 := result.val
  exact ⟨s37, ⟨result.property, safeCandidate37 primitive rows s b (fit "candidate_vmul_11" 65536 (by decide)) (fit "candidate_vmul_12" 65536 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vsub" 65536 (by decide)))⟩,
    frameCandidate37 primitive rows s, stageWordsCandidate37 primitive rows s rowsFit keep_candidate_vmul_11_36 words36⟩

private theorem executeCandidate37Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmul_11_36 : MemoryAs s "candidate_vmul_11" 65536 (fun _ => bf plus16))
    (words36 : MemoryAs s "candidate_vmul_12" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate37.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate37_exact]
  exact executeCandidate37At primitive b fit s 65536 (Nat.le_refl _) keep_candidate_vmul_11_36 words36

private theorem executeCandidate38At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_candidate_vmm_1_37 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate38 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_13" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_13" rows (fun _ => bf plus16) := by
  let result := runCandidate38 primitive rows s
  let s38 := result.val
  exact ⟨s38, ⟨result.property, safeCandidate38 primitive rows s b (fit "candidate_vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_13" 65536 (by decide)))⟩,
    frameCandidate38 primitive rows s, stageWordsCandidate38 primitive rows s rowsFit keep_candidate_vmm_1_37⟩

private theorem executeCandidate38Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_1_37 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate38.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_13" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_13" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate38_exact]
  exact executeCandidate38At primitive b fit s 65536 (Nat.le_refl _) keep_candidate_vmm_1_37

private theorem executeCandidate39At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_candidate_vmm_1_38 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthCandidate39 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_14" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_14" rows (fun _ => bf plus16) := by
  let result := runCandidate39 primitive rows s
  let s39 := result.val
  exact ⟨s39, ⟨result.property, safeCandidate39 primitive rows s b (fit "candidate_vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_14" 65536 (by decide)))⟩,
    frameCandidate39 primitive rows s, stageWordsCandidate39 primitive rows s rowsFit keep_candidate_vmm_1_38⟩

private theorem executeCandidate39Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_1_38 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b candidate39.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_14" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_14" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate39_exact]
  exact executeCandidate39At primitive b fit s 65536 (Nat.le_refl _) keep_candidate_vmm_1_38

private theorem executeCandidate40At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_candidate_vmul_13_39 : MemoryAs s "candidate_vmul_13" 65536 (fun _ => bf plus16))
    (words39 : MemoryAs s "candidate_vmul_14" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate40 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_4" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_4" rows (fun _ => bf plus16) := by
  let result := runCandidate40 primitive rows s
  let s40 := result.val
  exact ⟨s40, ⟨result.property, safeCandidate40 primitive rows s b (fit "candidate_vmul_13" 65536 (by decide)) (fit "candidate_vmul_14" 65536 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vadd_4" 65536 (by decide)))⟩,
    frameCandidate40 primitive rows s, stageWordsCandidate40 primitive rows s rowsFit keep_candidate_vmul_13_39 words39⟩

private theorem executeCandidate40Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmul_13_39 : MemoryAs s "candidate_vmul_13" 65536 (fun _ => bf plus16))
    (words39 : MemoryAs s "candidate_vmul_14" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate40.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_4" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_4" 65536 (fun _ => bf plus16) := by
  rw [← widthCandidate40_exact]
  exact executeCandidate40At primitive b fit s 65536 (Nat.le_refl _) keep_candidate_vmul_13_39 words39

private theorem executeCandidate41At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (keep_candidate_vsub_40 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16))
    (words40 : MemoryAs s "candidate_vadd_4" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate41 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat" rows (fun _ => bf plus16) := by
  let result := runCandidate41 primitive rows s
  let s41 := result.val
  exact ⟨s41, ⟨result.property, safeCandidate41 primitive rows s b (fit "candidate_vsub" 65536 (by decide)) (fit "candidate_vadd_4" 65536 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vcat" 131072 (by decide)))⟩,
    frameCandidate41 primitive rows s, stageWordsCandidate41 primitive rows s rowsFit keep_candidate_vsub_40 words40⟩

private theorem executeCandidate41Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vsub_40 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16))
    (words40 : MemoryAs s "candidate_vadd_4" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate41.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) := by
  rw [← widthCandidate41_exact]
  exact executeCandidate41At primitive b fit s 131072 (Nat.le_refl _) keep_candidate_vsub_40 words40

private theorem executeCandidate42At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmm_2_41 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthCandidate42 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_15" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_15" rows (fun _ => bf plus16) := by
  let result := runCandidate42 primitive rows s
  let s42 := result.val
  exact ⟨s42, ⟨result.property, safeCandidate42 primitive rows s b (fit "candidate_vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_15" 8192 (by decide)))⟩,
    frameCandidate42 primitive rows s, stageWordsCandidate42 primitive rows s rowsFit keep_candidate_vmm_2_41⟩

private theorem executeCandidate42Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_2_41 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b candidate42.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_15" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_15" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate42_exact]
  exact executeCandidate42At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmm_2_41

private theorem executeCandidate43At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmm_2_42 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthCandidate43 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_16" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_16" rows (fun _ => bf plus16) := by
  let result := runCandidate43 primitive rows s
  let s43 := result.val
  exact ⟨s43, ⟨result.property, safeCandidate43 primitive rows s b (fit "candidate_vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_16" 8192 (by decide)))⟩,
    frameCandidate43 primitive rows s, stageWordsCandidate43 primitive rows s rowsFit keep_candidate_vmm_2_42⟩

private theorem executeCandidate43Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_2_42 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b candidate43.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_16" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_16" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate43_exact]
  exact executeCandidate43At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmm_2_42

private theorem executeCandidate44At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmul_15_43 : MemoryAs s "candidate_vmul_15" 8192 (fun _ => bf plus16))
    (words43 : MemoryAs s "candidate_vmul_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate44 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_1" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_1" rows (fun _ => bf plus16) := by
  let result := runCandidate44 primitive rows s
  let s44 := result.val
  exact ⟨s44, ⟨result.property, safeCandidate44 primitive rows s b (fit "candidate_vmul_15" 8192 (by decide)) (fit "candidate_vmul_16" 8192 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vsub_1" 8192 (by decide)))⟩,
    frameCandidate44 primitive rows s, stageWordsCandidate44 primitive rows s rowsFit keep_candidate_vmul_15_43 words43⟩

private theorem executeCandidate44Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmul_15_43 : MemoryAs s "candidate_vmul_15" 8192 (fun _ => bf plus16))
    (words43 : MemoryAs s "candidate_vmul_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate44.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vsub_1" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vsub_1" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate44_exact]
  exact executeCandidate44At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmul_15_43 words43

private theorem executeCandidate45At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmm_2_44 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthCandidate45 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_17" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_17" rows (fun _ => bf plus16) := by
  let result := runCandidate45 primitive rows s
  let s45 := result.val
  exact ⟨s45, ⟨result.property, safeCandidate45 primitive rows s b (fit "candidate_vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_17" 8192 (by decide)))⟩,
    frameCandidate45 primitive rows s, stageWordsCandidate45 primitive rows s rowsFit keep_candidate_vmm_2_44⟩

private theorem executeCandidate45Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_2_44 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b candidate45.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_17" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_17" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate45_exact]
  exact executeCandidate45At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmm_2_44

private theorem executeCandidate46At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmm_2_45 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthCandidate46 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_18" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_18" rows (fun _ => bf plus16) := by
  let result := runCandidate46 primitive rows s
  let s46 := result.val
  exact ⟨s46, ⟨result.property, safeCandidate46 primitive rows s b (fit "candidate_vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vmul_18" 8192 (by decide)))⟩,
    frameCandidate46 primitive rows s, stageWordsCandidate46 primitive rows s rowsFit keep_candidate_vmm_2_45⟩

private theorem executeCandidate46Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmm_2_45 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b candidate46.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vmul_18" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vmul_18" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate46_exact]
  exact executeCandidate46At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmm_2_45

private theorem executeCandidate47At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_candidate_vmul_17_46 : MemoryAs s "candidate_vmul_17" 8192 (fun _ => bf plus16))
    (words46 : MemoryAs s "candidate_vmul_18" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate47 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_5" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_5" rows (fun _ => bf plus16) := by
  let result := runCandidate47 primitive rows s
  let s47 := result.val
  exact ⟨s47, ⟨result.property, safeCandidate47 primitive rows s b (fit "candidate_vmul_17" 8192 (by decide)) (fit "candidate_vmul_18" 8192 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vadd_5" 8192 (by decide)))⟩,
    frameCandidate47 primitive rows s, stageWordsCandidate47 primitive rows s rowsFit keep_candidate_vmul_17_46 words46⟩

private theorem executeCandidate47Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vmul_17_46 : MemoryAs s "candidate_vmul_17" 8192 (fun _ => bf plus16))
    (words46 : MemoryAs s "candidate_vmul_18" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate47.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vadd_5" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vadd_5" 8192 (fun _ => bf plus16) := by
  rw [← widthCandidate47_exact]
  exact executeCandidate47At primitive b fit s 8192 (Nat.le_refl _) keep_candidate_vmul_17_46 words46

private theorem executeCandidate48At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (keep_candidate_vsub_1_47 : MemoryAs s "candidate_vsub_1" 8192 (fun _ => bf plus16))
    (words47 : MemoryAs s "candidate_vadd_5" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthCandidate48 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_1" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_1" rows (fun _ => bf plus16) := by
  let result := runCandidate48 primitive rows s
  let s48 := result.val
  exact ⟨s48, ⟨result.property, safeCandidate48 primitive rows s b (fit "candidate_vsub_1" 8192 (by decide)) (fit "candidate_vadd_5" 8192 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vcat_1" 16384 (by decide)))⟩,
    frameCandidate48 primitive rows s, stageWordsCandidate48 primitive rows s rowsFit keep_candidate_vsub_1_47 words47⟩

private theorem executeCandidate48Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_candidate_vsub_1_47 : MemoryAs s "candidate_vsub_1" 8192 (fun _ => bf plus16))
    (words47 : MemoryAs s "candidate_vadd_5" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b candidate48.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "candidate_vcat_1" ∨ 16384 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  rw [← widthCandidate48_exact]
  exact executeCandidate48At primitive b fit s 16384 (Nat.le_refl _) keep_candidate_vsub_1_47 words47

private theorem candidate_chunk4_part1 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vmm_2 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate35.surfaceBody ++
      candidate36.surfaceBody ++
      candidate37.surfaceBody ++
      candidate38.surfaceBody) s t ∧
      MemoryAs t "candidate_vmul_13" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vsub" 65536 (fun _ => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s35, trace35, frame35, words35⟩ :=
    executeCandidate35Exact primitive b fit s mem_candidate_vmm_1
  have keep_candidate_vmm_1_35 : MemoryAs s35 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame35 (by decide) mem_candidate_vmm_1
  have keep_candidate_vmm_2_35 : MemoryAs s35 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame35 (by decide) mem_candidate_vmm_2
  have keep_candidate_vto_copy_19_35 : MemoryAs s35 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_19
  have keep_candidate_vto_copy_5_35 : MemoryAs s35 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_35 : MemoryAs s35 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame35 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s36, trace36, frame36, words36⟩ :=
    executeCandidate36Exact primitive b fit s35 keep_candidate_vmm_1_35
  have keep_candidate_vmm_1_36 : MemoryAs s36 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame36 (by decide) keep_candidate_vmm_1_35
  have keep_candidate_vmm_2_36 : MemoryAs s36 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame36 (by decide) keep_candidate_vmm_2_35
  have keep_candidate_vto_copy_19_36 : MemoryAs s36 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_19_35
  have keep_candidate_vto_copy_5_36 : MemoryAs s36 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_5_35
  have keep_candidate_vto_copy_6_36 : MemoryAs s36 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame36 (by decide) keep_candidate_vto_copy_6_35
  have keep_candidate_vmul_11_36 : MemoryAs s36 "candidate_vmul_11" 65536 (fun _ => bf plus16) :=
    memory_preserve frame36 (by decide) words35
  obtain ⟨s37, trace37, frame37, words37⟩ :=
    executeCandidate37Exact primitive b fit s36 keep_candidate_vmul_11_36 words36
  have keep_candidate_vmm_1_37 : MemoryAs s37 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame37 (by decide) keep_candidate_vmm_1_36
  have keep_candidate_vmm_2_37 : MemoryAs s37 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame37 (by decide) keep_candidate_vmm_2_36
  have keep_candidate_vto_copy_19_37 : MemoryAs s37 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_19_36
  have keep_candidate_vto_copy_5_37 : MemoryAs s37 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_5_36
  have keep_candidate_vto_copy_6_37 : MemoryAs s37 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame37 (by decide) keep_candidate_vto_copy_6_36
  obtain ⟨s38, trace38, frame38, words38⟩ :=
    executeCandidate38Exact primitive b fit s37 keep_candidate_vmm_1_37
  have keep_candidate_vmm_1_38 : MemoryAs s38 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame38 (by decide) keep_candidate_vmm_1_37
  have keep_candidate_vmm_2_38 : MemoryAs s38 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame38 (by decide) keep_candidate_vmm_2_37
  have keep_candidate_vto_copy_19_38 : MemoryAs s38 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_19_37
  have keep_candidate_vto_copy_5_38 : MemoryAs s38 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_5_37
  have keep_candidate_vto_copy_6_38 : MemoryAs s38 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame38 (by decide) keep_candidate_vto_copy_6_37
  have keep_candidate_vsub_38 : MemoryAs s38 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame38 (by decide) words37
  refine ⟨s38, ⟨(((trace35).concat trace36).concat trace37).concat trace38, words38, keep_candidate_vmm_1_38, keep_candidate_vmm_2_38, keep_candidate_vto_copy_19_38, keep_candidate_vto_copy_5_38, keep_candidate_vto_copy_6_38, keep_candidate_vsub_38⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s38.mem r i = s37.mem r i := frame38 r i (Or.inl (other "candidate_vmul_13" (by decide)))
    _ = s36.mem r i := frame37 r i (Or.inl (other "candidate_vsub" (by decide)))
    _ = s35.mem r i := frame36 r i (Or.inl (other "candidate_vmul_12" (by decide)))
    _ = s.mem r i := frame35 r i (Or.inl (other "candidate_vmul_11" (by decide)))

private theorem candidate_chunk4_part2 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r) (s : State Word)
    (words38 : MemoryAs s "candidate_vmul_13" 65536 (fun _ => bf plus16))
    (keep_candidate_vmm_1_38 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_candidate_vmm_2_38 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_38 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_38 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_38 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (keep_candidate_vsub_38 : MemoryAs s "candidate_vsub" 65536 (fun _ => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate39.surfaceBody ++
      candidate40.surfaceBody ++
      candidate41.surfaceBody) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s39, trace39, frame39, words39⟩ :=
    executeCandidate39Exact primitive b fit s keep_candidate_vmm_1_38
  have keep_candidate_vmm_1_39 : MemoryAs s39 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame39 (by decide) keep_candidate_vmm_1_38
  have keep_candidate_vmm_2_39 : MemoryAs s39 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame39 (by decide) keep_candidate_vmm_2_38
  have keep_candidate_vto_copy_19_39 : MemoryAs s39 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_19_38
  have keep_candidate_vto_copy_5_39 : MemoryAs s39 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_5_38
  have keep_candidate_vto_copy_6_39 : MemoryAs s39 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame39 (by decide) keep_candidate_vto_copy_6_38
  have keep_candidate_vsub_39 : MemoryAs s39 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) keep_candidate_vsub_38
  have keep_candidate_vmul_13_39 : MemoryAs s39 "candidate_vmul_13" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) words38
  obtain ⟨s40, trace40, frame40, words40⟩ :=
    executeCandidate40Exact primitive b fit s39 keep_candidate_vmul_13_39 words39
  have keep_candidate_vmm_1_40 : MemoryAs s40 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame40 (by decide) keep_candidate_vmm_1_39
  have keep_candidate_vmm_2_40 : MemoryAs s40 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame40 (by decide) keep_candidate_vmm_2_39
  have keep_candidate_vto_copy_19_40 : MemoryAs s40 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_19_39
  have keep_candidate_vto_copy_5_40 : MemoryAs s40 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_5_39
  have keep_candidate_vto_copy_6_40 : MemoryAs s40 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame40 (by decide) keep_candidate_vto_copy_6_39
  have keep_candidate_vsub_40 : MemoryAs s40 "candidate_vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame40 (by decide) keep_candidate_vsub_39
  obtain ⟨s41, trace41, frame41, words41⟩ :=
    executeCandidate41Exact primitive b fit s40 keep_candidate_vsub_40 words40
  have keep_candidate_vmm_1_41 : MemoryAs s41 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame41 (by decide) keep_candidate_vmm_1_40
  have keep_candidate_vmm_2_41 : MemoryAs s41 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame41 (by decide) keep_candidate_vmm_2_40
  have keep_candidate_vto_copy_19_41 : MemoryAs s41 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_19_40
  have keep_candidate_vto_copy_5_41 : MemoryAs s41 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_5_40
  have keep_candidate_vto_copy_6_41 : MemoryAs s41 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame41 (by decide) keep_candidate_vto_copy_6_40
  refine ⟨s41, ⟨((trace39).concat trace40).concat trace41, words41, keep_candidate_vmm_1_41, keep_candidate_vmm_2_41, keep_candidate_vto_copy_19_41, keep_candidate_vto_copy_5_41, keep_candidate_vto_copy_6_41⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s41.mem r i = s40.mem r i := frame41 r i (Or.inl (other "candidate_vcat" (by decide)))
    _ = s39.mem r i := frame40 r i (Or.inl (other "candidate_vadd_4" (by decide)))
    _ = s.mem r i := frame39 r i (Or.inl (other "candidate_vmul_14" (by decide)))

private theorem candidate_chunk4_part3 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r) (s : State Word)
    (words41 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keep_candidate_vmm_1_41 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_candidate_vmm_2_41 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_41 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_41 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_41 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate42.surfaceBody ++
      candidate43.surfaceBody ++
      candidate44.surfaceBody ++
      candidate45.surfaceBody) s t ∧
      MemoryAs t "candidate_vmul_17" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vsub_1" 8192 (fun _ => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s42, trace42, frame42, words42⟩ :=
    executeCandidate42Exact primitive b fit s keep_candidate_vmm_2_41
  have keep_candidate_vmm_1_42 : MemoryAs s42 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame42 (by decide) keep_candidate_vmm_1_41
  have keep_candidate_vmm_2_42 : MemoryAs s42 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame42 (by decide) keep_candidate_vmm_2_41
  have keep_candidate_vto_copy_19_42 : MemoryAs s42 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_19_41
  have keep_candidate_vto_copy_5_42 : MemoryAs s42 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_5_41
  have keep_candidate_vto_copy_6_42 : MemoryAs s42 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame42 (by decide) keep_candidate_vto_copy_6_41
  have keep_candidate_vcat_42 : MemoryAs s42 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) words41
  obtain ⟨s43, trace43, frame43, words43⟩ :=
    executeCandidate43Exact primitive b fit s42 keep_candidate_vmm_2_42
  have keep_candidate_vmm_1_43 : MemoryAs s43 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame43 (by decide) keep_candidate_vmm_1_42
  have keep_candidate_vmm_2_43 : MemoryAs s43 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame43 (by decide) keep_candidate_vmm_2_42
  have keep_candidate_vto_copy_19_43 : MemoryAs s43 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_19_42
  have keep_candidate_vto_copy_5_43 : MemoryAs s43 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_5_42
  have keep_candidate_vto_copy_6_43 : MemoryAs s43 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame43 (by decide) keep_candidate_vto_copy_6_42
  have keep_candidate_vcat_43 : MemoryAs s43 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame43 (by decide) keep_candidate_vcat_42
  have keep_candidate_vmul_15_43 : MemoryAs s43 "candidate_vmul_15" 8192 (fun _ => bf plus16) :=
    memory_preserve frame43 (by decide) words42
  obtain ⟨s44, trace44, frame44, words44⟩ :=
    executeCandidate44Exact primitive b fit s43 keep_candidate_vmul_15_43 words43
  have keep_candidate_vmm_1_44 : MemoryAs s44 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame44 (by decide) keep_candidate_vmm_1_43
  have keep_candidate_vmm_2_44 : MemoryAs s44 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame44 (by decide) keep_candidate_vmm_2_43
  have keep_candidate_vto_copy_19_44 : MemoryAs s44 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_19_43
  have keep_candidate_vto_copy_5_44 : MemoryAs s44 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_5_43
  have keep_candidate_vto_copy_6_44 : MemoryAs s44 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame44 (by decide) keep_candidate_vto_copy_6_43
  have keep_candidate_vcat_44 : MemoryAs s44 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame44 (by decide) keep_candidate_vcat_43
  obtain ⟨s45, trace45, frame45, words45⟩ :=
    executeCandidate45Exact primitive b fit s44 keep_candidate_vmm_2_44
  have keep_candidate_vmm_1_45 : MemoryAs s45 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame45 (by decide) keep_candidate_vmm_1_44
  have keep_candidate_vmm_2_45 : MemoryAs s45 "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame45 (by decide) keep_candidate_vmm_2_44
  have keep_candidate_vto_copy_19_45 : MemoryAs s45 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_19_44
  have keep_candidate_vto_copy_5_45 : MemoryAs s45 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_5_44
  have keep_candidate_vto_copy_6_45 : MemoryAs s45 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame45 (by decide) keep_candidate_vto_copy_6_44
  have keep_candidate_vcat_45 : MemoryAs s45 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) keep_candidate_vcat_44
  have keep_candidate_vsub_1_45 : MemoryAs s45 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) words44
  refine ⟨s45, ⟨(((trace42).concat trace43).concat trace44).concat trace45, words45, keep_candidate_vmm_1_45, keep_candidate_vmm_2_45, keep_candidate_vto_copy_19_45, keep_candidate_vto_copy_5_45, keep_candidate_vto_copy_6_45, keep_candidate_vcat_45, keep_candidate_vsub_1_45⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s45.mem r i = s44.mem r i := frame45 r i (Or.inl (other "candidate_vmul_17" (by decide)))
    _ = s43.mem r i := frame44 r i (Or.inl (other "candidate_vsub_1" (by decide)))
    _ = s42.mem r i := frame43 r i (Or.inl (other "candidate_vmul_16" (by decide)))
    _ = s.mem r i := frame42 r i (Or.inl (other "candidate_vmul_15" (by decide)))

private theorem candidate_chunk4_part4 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r) (s : State Word)
    (words45 : MemoryAs s "candidate_vmul_17" 8192 (fun _ => bf plus16))
    (keep_candidate_vmm_1_45 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_candidate_vmm_2_45 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_candidate_vto_copy_19_45 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_45 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_45 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16))
    (keep_candidate_vcat_45 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keep_candidate_vsub_1_45 : MemoryAs s "candidate_vsub_1" 8192 (fun _ => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate46.surfaceBody ++
      candidate47.surfaceBody ++
      candidate48.surfaceBody) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s46, trace46, frame46, words46⟩ :=
    executeCandidate46Exact primitive b fit s keep_candidate_vmm_2_45
  have keep_candidate_vmm_1_46 : MemoryAs s46 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame46 (by decide) keep_candidate_vmm_1_45
  have keep_candidate_vto_copy_19_46 : MemoryAs s46 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_19_45
  have keep_candidate_vto_copy_5_46 : MemoryAs s46 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_5_45
  have keep_candidate_vto_copy_6_46 : MemoryAs s46 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vto_copy_6_45
  have keep_candidate_vcat_46 : MemoryAs s46 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vcat_45
  have keep_candidate_vsub_1_46 : MemoryAs s46 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_candidate_vsub_1_45
  have keep_candidate_vmul_17_46 : MemoryAs s46 "candidate_vmul_17" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) words45
  obtain ⟨s47, trace47, frame47, words47⟩ :=
    executeCandidate47Exact primitive b fit s46 keep_candidate_vmul_17_46 words46
  have keep_candidate_vmm_1_47 : MemoryAs s47 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame47 (by decide) keep_candidate_vmm_1_46
  have keep_candidate_vto_copy_19_47 : MemoryAs s47 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_19_46
  have keep_candidate_vto_copy_5_47 : MemoryAs s47 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_5_46
  have keep_candidate_vto_copy_6_47 : MemoryAs s47 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vto_copy_6_46
  have keep_candidate_vcat_47 : MemoryAs s47 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vcat_46
  have keep_candidate_vsub_1_47 : MemoryAs s47 "candidate_vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_candidate_vsub_1_46
  obtain ⟨s48, trace48, frame48, words48⟩ :=
    executeCandidate48Exact primitive b fit s47 keep_candidate_vsub_1_47 words47
  have keep_candidate_vmm_1_48 : MemoryAs s48 "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame48 (by decide) keep_candidate_vmm_1_47
  have keep_candidate_vto_copy_19_48 : MemoryAs s48 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_19_47
  have keep_candidate_vto_copy_5_48 : MemoryAs s48 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_5_47
  have keep_candidate_vto_copy_6_48 : MemoryAs s48 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame48 (by decide) keep_candidate_vto_copy_6_47
  have keep_candidate_vcat_48 : MemoryAs s48 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) keep_candidate_vcat_47
  refine ⟨s48, ⟨((trace46).concat trace47).concat trace48, keep_candidate_vcat_48, words48, keep_candidate_vmm_1_48, keep_candidate_vto_copy_19_48, keep_candidate_vto_copy_5_48, keep_candidate_vto_copy_6_48⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ candidate_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s48.mem r i = s47.mem r i := frame48 r i (Or.inl (other "candidate_vcat_1" (by decide)))
    _ = s46.mem r i := frame47 r i (Or.inl (other "candidate_vadd_5" (by decide)))
    _ = s.mem r i := frame46 r i (Or.inl (other "candidate_vmul_18" (by decide)))

theorem candidate_chunk4_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ b r) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vmm_2 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (candidate35.surfaceBody ++
      candidate36.surfaceBody ++
      candidate37.surfaceBody ++
      candidate38.surfaceBody ++
      candidate39.surfaceBody ++
      candidate40.surfaceBody ++
      candidate41.surfaceBody ++
      candidate42.surfaceBody ++
      candidate43.surfaceBody ++
      candidate44.surfaceBody ++
      candidate45.surfaceBody ++
      candidate46.surfaceBody ++
      candidate47.surfaceBody ++
      candidate48.surfaceBody) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ candidate_chunk4_writes → t.mem r i = s.mem r i := by
  obtain ⟨after1, ⟨trace1, words38, keep_candidate_vmm_1_38, keep_candidate_vmm_2_38, keep_candidate_vto_copy_19_38, keep_candidate_vto_copy_5_38, keep_candidate_vto_copy_6_38, keep_candidate_vsub_38⟩, frame1⟩ :=
    candidate_chunk4_part1 rest b fit s mem_candidate_vmm_1 mem_candidate_vmm_2 mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6
  obtain ⟨after2, ⟨trace2, words41, keep_candidate_vmm_1_41, keep_candidate_vmm_2_41, keep_candidate_vto_copy_19_41, keep_candidate_vto_copy_5_41, keep_candidate_vto_copy_6_41⟩, frame2⟩ :=
    candidate_chunk4_part2 rest b fit after1 words38 keep_candidate_vmm_1_38 keep_candidate_vmm_2_38 keep_candidate_vto_copy_19_38 keep_candidate_vto_copy_5_38 keep_candidate_vto_copy_6_38 keep_candidate_vsub_38
  obtain ⟨after3, ⟨trace3, words45, keep_candidate_vmm_1_45, keep_candidate_vmm_2_45, keep_candidate_vto_copy_19_45, keep_candidate_vto_copy_5_45, keep_candidate_vto_copy_6_45, keep_candidate_vcat_45, keep_candidate_vsub_1_45⟩, frame3⟩ :=
    candidate_chunk4_part3 rest b fit after2 words41 keep_candidate_vmm_1_41 keep_candidate_vmm_2_41 keep_candidate_vto_copy_19_41 keep_candidate_vto_copy_5_41 keep_candidate_vto_copy_6_41
  obtain ⟨after4, ⟨trace4, keep_candidate_vcat_48, words48, keep_candidate_vmm_1_48, keep_candidate_vto_copy_19_48, keep_candidate_vto_copy_5_48, keep_candidate_vto_copy_6_48⟩, frame4⟩ :=
    candidate_chunk4_part4 rest b fit after3 words45 keep_candidate_vmm_1_45 keep_candidate_vmm_2_45 keep_candidate_vto_copy_19_45 keep_candidate_vto_copy_5_45 keep_candidate_vto_copy_6_45 keep_candidate_vcat_45 keep_candidate_vsub_1_45
  refine ⟨after4, ⟨?_, keep_candidate_vcat_48, words48, keep_candidate_vmm_1_48, keep_candidate_vto_copy_19_48, keep_candidate_vto_copy_5_48, keep_candidate_vto_copy_6_48⟩, ?_⟩
  · simpa only [List.append_assoc] using (trace1.concat (trace2.concat (trace3.concat (trace4))))
  · intro r i fresh
    calc
      after4.mem r i = after3.mem r i := frame4 r i fresh
      _ = after2.mem r i := frame3 r i fresh
      _ = after1.mem r i := frame2 r i fresh
      _ = s.mem r i := frame1 r i fresh

theorem candidate_chunk4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_candidate_vmm_2 : MemoryAs s "candidate_vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate35.surfaceBody ++
      candidate36.surfaceBody ++
      candidate37.surfaceBody ++
      candidate38.surfaceBody ++
      candidate39.surfaceBody ++
      candidate40.surfaceBody ++
      candidate41.surfaceBody ++
      candidate42.surfaceBody ++
      candidate43.surfaceBody ++
      candidate44.surfaceBody ++
      candidate45.surfaceBody ++
      candidate46.surfaceBody ++
      candidate47.surfaceBody ++
      candidate48.surfaceBody) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  have covered : candidate_chunk4_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ candidate_chunk4_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := candidate_chunk4_with_frame rest b cap s
    mem_candidate_vmm_1 mem_candidate_vmm_2 mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6
  exact ⟨t,result⟩

#axiomsClean candidate_chunk4_with_frame

#axiomsClean candidate_chunk4

end
end VeriTile.Triton.FP.NonAbsorbWideScore
