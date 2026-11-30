import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original38Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original39Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original40Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original41Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original42Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original43Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original44Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original45Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original46Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original47Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original48Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original49Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original50Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original51Words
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
  runOriginal38 runOriginal39 runOriginal40 runOriginal41 runOriginal42 runOriginal43 runOriginal44
  runOriginal45 runOriginal46 runOriginal47 runOriginal48 runOriginal49 runOriginal50 runOriginal51

def original_chunk4_ports : List (RegionName × Nat) :=
  [("vadd_4", 65536), ("vadd_5", 8192), ("vcat", 131072), ("vcat_1", 16384),
   ("vmm_1", 393216), ("vmm_2", 81920), ("vmul_11", 65536), ("vmul_12", 65536),
   ("vmul_13", 65536), ("vmul_14", 65536), ("vmul_15", 8192), ("vmul_16", 8192),
   ("vmul_17", 8192), ("vmul_18", 8192), ("vsub", 65536), ("vsub_1", 8192)]

def original_chunk4_writes : List RegionName :=
  ["vmul_11", "vmul_12", "vsub", "vmul_13", "vmul_14", "vadd_4", "vcat", "vmul_15", "vmul_16", "vsub_1", "vmul_17", "vmul_18", "vadd_5", "vcat_1"]
attribute [local irreducible]
  original38 original39 original40 original41
  original42 original43 original44
  original45 original46 original47 original48
  original49 original50 original51

private theorem executeOriginal38At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthOriginal38 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_11" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_11" rows (fun _ => bf plus16) := by
  let result := runOriginal38 primitive rows s
  let s38 := result.val
  exact ⟨s38, ⟨result.property, safeOriginal38 primitive rows s b (fit "vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "vmul_11" 65536 (by decide)))⟩,
    frameOriginal38 primitive rows s, stageWordsOriginal38 primitive rows s rowsFit mem_vmm_1⟩

private theorem executeOriginal38Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b original38.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_11" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_11" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal38_exact]
  exact executeOriginal38At primitive b fit s 65536 (Nat.le_refl _) mem_vmm_1

private theorem executeOriginal39At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_vmm_1_38 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthOriginal39 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_12" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_12" rows (fun _ => bf plus16) := by
  let result := runOriginal39 primitive rows s
  let s39 := result.val
  exact ⟨s39, ⟨result.property, safeOriginal39 primitive rows s b (fit "vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "vmul_12" 65536 (by decide)))⟩,
    frameOriginal39 primitive rows s, stageWordsOriginal39 primitive rows s rowsFit keep_vmm_1_38⟩

private theorem executeOriginal39Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_1_38 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b original39.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_12" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_12" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal39_exact]
  exact executeOriginal39At primitive b fit s 65536 (Nat.le_refl _) keep_vmm_1_38

private theorem executeOriginal40At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_vmul_11_39 : MemoryAs s "vmul_11" 65536 (fun _ => bf plus16))
    (words39 : MemoryAs s "vmul_12" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal40 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vsub" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vsub" rows (fun _ => bf plus16) := by
  let result := runOriginal40 primitive rows s
  let s40 := result.val
  exact ⟨s40, ⟨result.property, safeOriginal40 primitive rows s b (fit "vmul_11" 65536 (by decide)) (fit "vmul_12" 65536 (by decide)) rowsFit (rowsFit.trans (fit "vsub" 65536 (by decide)))⟩,
    frameOriginal40 primitive rows s, stageWordsOriginal40 primitive rows s rowsFit keep_vmul_11_39 words39⟩

private theorem executeOriginal40Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmul_11_39 : MemoryAs s "vmul_11" 65536 (fun _ => bf plus16))
    (words39 : MemoryAs s "vmul_12" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original40.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vsub" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vsub" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal40_exact]
  exact executeOriginal40At primitive b fit s 65536 (Nat.le_refl _) keep_vmul_11_39 words39

private theorem executeOriginal41At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_vmm_1_40 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthOriginal41 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_13" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_13" rows (fun _ => bf plus16) := by
  let result := runOriginal41 primitive rows s
  let s41 := result.val
  exact ⟨s41, ⟨result.property, safeOriginal41 primitive rows s b (fit "vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "vmul_13" 65536 (by decide)))⟩,
    frameOriginal41 primitive rows s, stageWordsOriginal41 primitive rows s rowsFit keep_vmm_1_40⟩

private theorem executeOriginal41Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_1_40 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b original41.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_13" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_13" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal41_exact]
  exact executeOriginal41At primitive b fit s 65536 (Nat.le_refl _) keep_vmm_1_40

private theorem executeOriginal42At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_vmm_1_41 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b (widthOriginal42 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_14" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_14" rows (fun _ => bf plus16) := by
  let result := runOriginal42 primitive rows s
  let s42 := result.val
  exact ⟨s42, ⟨result.property, safeOriginal42 primitive rows s b (fit "vmm_1" 393216 (by decide)) rowsFit (rowsFit.trans (fit "vmul_14" 65536 (by decide)))⟩,
    frameOriginal42 primitive rows s, stageWordsOriginal42 primitive rows s rowsFit keep_vmm_1_41⟩

private theorem executeOriginal42Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_1_41 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0))))) :
    ∃ t, Trace (model primitive) b original42.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_14" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_14" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal42_exact]
  exact executeOriginal42At primitive b fit s 65536 (Nat.le_refl _) keep_vmm_1_41

private theorem executeOriginal43At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 65536)
    (keep_vmul_13_42 : MemoryAs s "vmul_13" 65536 (fun _ => bf plus16))
    (words42 : MemoryAs s "vmul_14" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal43 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vadd_4" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vadd_4" rows (fun _ => bf plus16) := by
  let result := runOriginal43 primitive rows s
  let s43 := result.val
  exact ⟨s43, ⟨result.property, safeOriginal43 primitive rows s b (fit "vmul_13" 65536 (by decide)) (fit "vmul_14" 65536 (by decide)) rowsFit (rowsFit.trans (fit "vadd_4" 65536 (by decide)))⟩,
    frameOriginal43 primitive rows s, stageWordsOriginal43 primitive rows s rowsFit keep_vmul_13_42 words42⟩

private theorem executeOriginal43Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmul_13_42 : MemoryAs s "vmul_13" 65536 (fun _ => bf plus16))
    (words42 : MemoryAs s "vmul_14" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original43.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vadd_4" ∨ 65536 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vadd_4" 65536 (fun _ => bf plus16) := by
  rw [← widthOriginal43_exact]
  exact executeOriginal43At primitive b fit s 65536 (Nat.le_refl _) keep_vmul_13_42 words42

private theorem executeOriginal44At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (keep_vsub_43 : MemoryAs s "vsub" 65536 (fun _ => bf plus16))
    (words43 : MemoryAs s "vadd_4" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal44 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vcat" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vcat" rows (fun _ => bf plus16) := by
  let result := runOriginal44 primitive rows s
  let s44 := result.val
  exact ⟨s44, ⟨result.property, safeOriginal44 primitive rows s b (fit "vsub" 65536 (by decide)) (fit "vadd_4" 65536 (by decide)) rowsFit (rowsFit.trans (fit "vcat" 131072 (by decide)))⟩,
    frameOriginal44 primitive rows s, stageWordsOriginal44 primitive rows s rowsFit keep_vsub_43 words43⟩

private theorem executeOriginal44Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vsub_43 : MemoryAs s "vsub" 65536 (fun _ => bf plus16))
    (words43 : MemoryAs s "vadd_4" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original44.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vcat" ∨ 131072 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) := by
  rw [← widthOriginal44_exact]
  exact executeOriginal44At primitive b fit s 131072 (Nat.le_refl _) keep_vsub_43 words43

private theorem executeOriginal45At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmm_2_44 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthOriginal45 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_15" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_15" rows (fun _ => bf plus16) := by
  let result := runOriginal45 primitive rows s
  let s45 := result.val
  exact ⟨s45, ⟨result.property, safeOriginal45 primitive rows s b (fit "vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "vmul_15" 8192 (by decide)))⟩,
    frameOriginal45 primitive rows s, stageWordsOriginal45 primitive rows s rowsFit keep_vmm_2_44⟩

private theorem executeOriginal45Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_2_44 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b original45.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_15" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_15" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal45_exact]
  exact executeOriginal45At primitive b fit s 8192 (Nat.le_refl _) keep_vmm_2_44

private theorem executeOriginal46At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmm_2_45 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthOriginal46 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_16" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_16" rows (fun _ => bf plus16) := by
  let result := runOriginal46 primitive rows s
  let s46 := result.val
  exact ⟨s46, ⟨result.property, safeOriginal46 primitive rows s b (fit "vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "vmul_16" 8192 (by decide)))⟩,
    frameOriginal46 primitive rows s, stageWordsOriginal46 primitive rows s rowsFit keep_vmm_2_45⟩

private theorem executeOriginal46Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_2_45 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b original46.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_16" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_16" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal46_exact]
  exact executeOriginal46At primitive b fit s 8192 (Nat.le_refl _) keep_vmm_2_45

private theorem executeOriginal47At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmul_15_46 : MemoryAs s "vmul_15" 8192 (fun _ => bf plus16))
    (words46 : MemoryAs s "vmul_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal47 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vsub_1" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vsub_1" rows (fun _ => bf plus16) := by
  let result := runOriginal47 primitive rows s
  let s47 := result.val
  exact ⟨s47, ⟨result.property, safeOriginal47 primitive rows s b (fit "vmul_15" 8192 (by decide)) (fit "vmul_16" 8192 (by decide)) rowsFit (rowsFit.trans (fit "vsub_1" 8192 (by decide)))⟩,
    frameOriginal47 primitive rows s, stageWordsOriginal47 primitive rows s rowsFit keep_vmul_15_46 words46⟩

private theorem executeOriginal47Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmul_15_46 : MemoryAs s "vmul_15" 8192 (fun _ => bf plus16))
    (words46 : MemoryAs s "vmul_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original47.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vsub_1" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vsub_1" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal47_exact]
  exact executeOriginal47At primitive b fit s 8192 (Nat.le_refl _) keep_vmul_15_46 words46

private theorem executeOriginal48At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmm_2_47 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthOriginal48 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_17" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_17" rows (fun _ => bf plus16) := by
  let result := runOriginal48 primitive rows s
  let s48 := result.val
  exact ⟨s48, ⟨result.property, safeOriginal48 primitive rows s b (fit "vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "vmul_17" 8192 (by decide)))⟩,
    frameOriginal48 primitive rows s, stageWordsOriginal48 primitive rows s rowsFit keep_vmm_2_47⟩

private theorem executeOriginal48Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_2_47 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b original48.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_17" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_17" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal48_exact]
  exact executeOriginal48At primitive b fit s 8192 (Nat.le_refl _) keep_vmm_2_47

private theorem executeOriginal49At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmm_2_48 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b (widthOriginal49 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_18" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_18" rows (fun _ => bf plus16) := by
  let result := runOriginal49 primitive rows s
  let s49 := result.val
  exact ⟨s49, ⟨result.property, safeOriginal49 primitive rows s b (fit "vmm_2" 81920 (by decide)) rowsFit (rowsFit.trans (fit "vmul_18" 8192 (by decide)))⟩,
    frameOriginal49 primitive rows s, stageWordsOriginal49 primitive rows s rowsFit keep_vmm_2_48⟩

private theorem executeOriginal49Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmm_2_48 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256))))) :
    ∃ t, Trace (model primitive) b original49.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vmul_18" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vmul_18" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal49_exact]
  exact executeOriginal49At primitive b fit s 8192 (Nat.le_refl _) keep_vmm_2_48

private theorem executeOriginal50At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 8192)
    (keep_vmul_17_49 : MemoryAs s "vmul_17" 8192 (fun _ => bf plus16))
    (words49 : MemoryAs s "vmul_18" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal50 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vadd_5" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vadd_5" rows (fun _ => bf plus16) := by
  let result := runOriginal50 primitive rows s
  let s50 := result.val
  exact ⟨s50, ⟨result.property, safeOriginal50 primitive rows s b (fit "vmul_17" 8192 (by decide)) (fit "vmul_18" 8192 (by decide)) rowsFit (rowsFit.trans (fit "vadd_5" 8192 (by decide)))⟩,
    frameOriginal50 primitive rows s, stageWordsOriginal50 primitive rows s rowsFit keep_vmul_17_49 words49⟩

private theorem executeOriginal50Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vmul_17_49 : MemoryAs s "vmul_17" 8192 (fun _ => bf plus16))
    (words49 : MemoryAs s "vmul_18" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original50.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vadd_5" ∨ 8192 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vadd_5" 8192 (fun _ => bf plus16) := by
  rw [← widthOriginal50_exact]
  exact executeOriginal50At primitive b fit s 8192 (Nat.le_refl _) keep_vmul_17_49 words49

private theorem executeOriginal51At (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (keep_vsub_1_50 : MemoryAs s "vsub_1" 8192 (fun _ => bf plus16))
    (words50 : MemoryAs s "vadd_5" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b (widthOriginal51 rows).surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vcat_1" ∨ rows ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vcat_1" rows (fun _ => bf plus16) := by
  let result := runOriginal51 primitive rows s
  let s51 := result.val
  exact ⟨s51, ⟨result.property, safeOriginal51 primitive rows s b (fit "vsub_1" 8192 (by decide)) (fit "vadd_5" 8192 (by decide)) rowsFit (rowsFit.trans (fit "vcat_1" 16384 (by decide)))⟩,
    frameOriginal51 primitive rows s, stageWordsOriginal51 primitive rows s rowsFit keep_vsub_1_50 words50⟩

private theorem executeOriginal51Exact (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r)
    (s : State Word)
    (keep_vsub_1_50 : MemoryAs s "vsub_1" 8192 (fun _ => bf plus16))
    (words50 : MemoryAs s "vadd_5" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (model primitive) b original51.surfaceBody s t ∧
      (∀ (x : RegionName) (off : Nat), x ≠ "vcat_1" ∨ 16384 ≤ off → t.mem x off = s.mem x off) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) := by
  rw [← widthOriginal51_exact]
  exact executeOriginal51At primitive b fit s 16384 (Nat.le_refl _) keep_vsub_1_50 words50

private theorem original_chunk4_part1 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r) (s : State Word)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original38.surfaceBody ++
      original39.surfaceBody ++
      original40.surfaceBody ++
      original41.surfaceBody) s t ∧
      MemoryAs t "vmul_13" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "vsub" 65536 (fun _ => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s38, trace38, frame38, words38⟩ :=
    executeOriginal38Exact primitive b fit s mem_vmm_1
  have keep_vmasked_fill_38 : MemoryAs s38 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame38 (by decide) mem_vmasked_fill
  have keep_vmm_1_38 : MemoryAs s38 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame38 (by decide) mem_vmm_1
  have keep_vmm_2_38 : MemoryAs s38 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame38 (by decide) mem_vmm_2
  have keep_vmm_3_38 : MemoryAs s38 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame38 (by decide) mem_vmm_3
  have keep_vto_copy_6_38 : MemoryAs s38 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame38 (by decide) mem_vto_copy_6
  obtain ⟨s39, trace39, frame39, words39⟩ :=
    executeOriginal39Exact primitive b fit s38 keep_vmm_1_38
  have keep_vmasked_fill_39 : MemoryAs s39 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame39 (by decide) keep_vmasked_fill_38
  have keep_vmm_1_39 : MemoryAs s39 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame39 (by decide) keep_vmm_1_38
  have keep_vmm_2_39 : MemoryAs s39 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame39 (by decide) keep_vmm_2_38
  have keep_vmm_3_39 : MemoryAs s39 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame39 (by decide) keep_vmm_3_38
  have keep_vto_copy_6_39 : MemoryAs s39 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame39 (by decide) keep_vto_copy_6_38
  have keep_vmul_11_39 : MemoryAs s39 "vmul_11" 65536 (fun _ => bf plus16) :=
    memory_preserve frame39 (by decide) words38
  obtain ⟨s40, trace40, frame40, words40⟩ :=
    executeOriginal40Exact primitive b fit s39 keep_vmul_11_39 words39
  have keep_vmasked_fill_40 : MemoryAs s40 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame40 (by decide) keep_vmasked_fill_39
  have keep_vmm_1_40 : MemoryAs s40 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame40 (by decide) keep_vmm_1_39
  have keep_vmm_2_40 : MemoryAs s40 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame40 (by decide) keep_vmm_2_39
  have keep_vmm_3_40 : MemoryAs s40 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame40 (by decide) keep_vmm_3_39
  have keep_vto_copy_6_40 : MemoryAs s40 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame40 (by decide) keep_vto_copy_6_39
  obtain ⟨s41, trace41, frame41, words41⟩ :=
    executeOriginal41Exact primitive b fit s40 keep_vmm_1_40
  have keep_vmasked_fill_41 : MemoryAs s41 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame41 (by decide) keep_vmasked_fill_40
  have keep_vmm_1_41 : MemoryAs s41 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame41 (by decide) keep_vmm_1_40
  have keep_vmm_2_41 : MemoryAs s41 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame41 (by decide) keep_vmm_2_40
  have keep_vmm_3_41 : MemoryAs s41 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame41 (by decide) keep_vmm_3_40
  have keep_vto_copy_6_41 : MemoryAs s41 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame41 (by decide) keep_vto_copy_6_40
  have keep_vsub_41 : MemoryAs s41 "vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame41 (by decide) words40
  refine ⟨s41, ⟨(((trace38).concat trace39).concat trace40).concat trace41, words41, keep_vmasked_fill_41, keep_vmm_1_41, keep_vmm_2_41, keep_vmm_3_41, keep_vto_copy_6_41, keep_vsub_41⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s41.mem r i = s40.mem r i := frame41 r i (Or.inl (other "vmul_13" (by decide)))
    _ = s39.mem r i := frame40 r i (Or.inl (other "vsub" (by decide)))
    _ = s38.mem r i := frame39 r i (Or.inl (other "vmul_12" (by decide)))
    _ = s.mem r i := frame38 r i (Or.inl (other "vmul_11" (by decide)))

private theorem original_chunk4_part2 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r) (s : State Word)
    (words41 : MemoryAs s "vmul_13" 65536 (fun _ => bf plus16))
    (keep_vmasked_fill_41 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_41 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_vmm_2_41 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_41 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_vto_copy_6_41 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16))
    (keep_vsub_41 : MemoryAs s "vsub" 65536 (fun _ => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original42.surfaceBody ++
      original43.surfaceBody ++
      original44.surfaceBody) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s42, trace42, frame42, words42⟩ :=
    executeOriginal42Exact primitive b fit s keep_vmm_1_41
  have keep_vmasked_fill_42 : MemoryAs s42 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame42 (by decide) keep_vmasked_fill_41
  have keep_vmm_1_42 : MemoryAs s42 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame42 (by decide) keep_vmm_1_41
  have keep_vmm_2_42 : MemoryAs s42 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame42 (by decide) keep_vmm_2_41
  have keep_vmm_3_42 : MemoryAs s42 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame42 (by decide) keep_vmm_3_41
  have keep_vto_copy_6_42 : MemoryAs s42 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame42 (by decide) keep_vto_copy_6_41
  have keep_vsub_42 : MemoryAs s42 "vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) keep_vsub_41
  have keep_vmul_13_42 : MemoryAs s42 "vmul_13" 65536 (fun _ => bf plus16) :=
    memory_preserve frame42 (by decide) words41
  obtain ⟨s43, trace43, frame43, words43⟩ :=
    executeOriginal43Exact primitive b fit s42 keep_vmul_13_42 words42
  have keep_vmasked_fill_43 : MemoryAs s43 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame43 (by decide) keep_vmasked_fill_42
  have keep_vmm_1_43 : MemoryAs s43 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame43 (by decide) keep_vmm_1_42
  have keep_vmm_2_43 : MemoryAs s43 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame43 (by decide) keep_vmm_2_42
  have keep_vmm_3_43 : MemoryAs s43 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame43 (by decide) keep_vmm_3_42
  have keep_vto_copy_6_43 : MemoryAs s43 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame43 (by decide) keep_vto_copy_6_42
  have keep_vsub_43 : MemoryAs s43 "vsub" 65536 (fun _ => bf plus16) :=
    memory_preserve frame43 (by decide) keep_vsub_42
  obtain ⟨s44, trace44, frame44, words44⟩ :=
    executeOriginal44Exact primitive b fit s43 keep_vsub_43 words43
  have keep_vmasked_fill_44 : MemoryAs s44 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame44 (by decide) keep_vmasked_fill_43
  have keep_vmm_1_44 : MemoryAs s44 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame44 (by decide) keep_vmm_1_43
  have keep_vmm_2_44 : MemoryAs s44 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame44 (by decide) keep_vmm_2_43
  have keep_vmm_3_44 : MemoryAs s44 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame44 (by decide) keep_vmm_3_43
  have keep_vto_copy_6_44 : MemoryAs s44 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame44 (by decide) keep_vto_copy_6_43
  refine ⟨s44, ⟨((trace42).concat trace43).concat trace44, words44, keep_vmasked_fill_44, keep_vmm_1_44, keep_vmm_2_44, keep_vmm_3_44, keep_vto_copy_6_44⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s44.mem r i = s43.mem r i := frame44 r i (Or.inl (other "vcat" (by decide)))
    _ = s42.mem r i := frame43 r i (Or.inl (other "vadd_4" (by decide)))
    _ = s.mem r i := frame42 r i (Or.inl (other "vmul_14" (by decide)))

private theorem original_chunk4_part3 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r) (s : State Word)
    (words44 : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (keep_vmasked_fill_44 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_44 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_vmm_2_44 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_44 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_vto_copy_6_44 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original45.surfaceBody ++
      original46.surfaceBody ++
      original47.surfaceBody ++
      original48.surfaceBody) s t ∧
      MemoryAs t "vmul_17" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vsub_1" 8192 (fun _ => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s45, trace45, frame45, words45⟩ :=
    executeOriginal45Exact primitive b fit s keep_vmm_2_44
  have keep_vmasked_fill_45 : MemoryAs s45 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame45 (by decide) keep_vmasked_fill_44
  have keep_vmm_1_45 : MemoryAs s45 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame45 (by decide) keep_vmm_1_44
  have keep_vmm_2_45 : MemoryAs s45 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame45 (by decide) keep_vmm_2_44
  have keep_vmm_3_45 : MemoryAs s45 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame45 (by decide) keep_vmm_3_44
  have keep_vto_copy_6_45 : MemoryAs s45 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame45 (by decide) keep_vto_copy_6_44
  have keep_vcat_45 : MemoryAs s45 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame45 (by decide) words44
  obtain ⟨s46, trace46, frame46, words46⟩ :=
    executeOriginal46Exact primitive b fit s45 keep_vmm_2_45
  have keep_vmasked_fill_46 : MemoryAs s46 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame46 (by decide) keep_vmasked_fill_45
  have keep_vmm_1_46 : MemoryAs s46 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame46 (by decide) keep_vmm_1_45
  have keep_vmm_2_46 : MemoryAs s46 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame46 (by decide) keep_vmm_2_45
  have keep_vmm_3_46 : MemoryAs s46 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame46 (by decide) keep_vmm_3_45
  have keep_vto_copy_6_46 : MemoryAs s46 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame46 (by decide) keep_vto_copy_6_45
  have keep_vcat_46 : MemoryAs s46 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) keep_vcat_45
  have keep_vmul_15_46 : MemoryAs s46 "vmul_15" 8192 (fun _ => bf plus16) :=
    memory_preserve frame46 (by decide) words45
  obtain ⟨s47, trace47, frame47, words47⟩ :=
    executeOriginal47Exact primitive b fit s46 keep_vmul_15_46 words46
  have keep_vmasked_fill_47 : MemoryAs s47 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame47 (by decide) keep_vmasked_fill_46
  have keep_vmm_1_47 : MemoryAs s47 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame47 (by decide) keep_vmm_1_46
  have keep_vmm_2_47 : MemoryAs s47 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame47 (by decide) keep_vmm_2_46
  have keep_vmm_3_47 : MemoryAs s47 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame47 (by decide) keep_vmm_3_46
  have keep_vto_copy_6_47 : MemoryAs s47 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame47 (by decide) keep_vto_copy_6_46
  have keep_vcat_47 : MemoryAs s47 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame47 (by decide) keep_vcat_46
  obtain ⟨s48, trace48, frame48, words48⟩ :=
    executeOriginal48Exact primitive b fit s47 keep_vmm_2_47
  have keep_vmasked_fill_48 : MemoryAs s48 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame48 (by decide) keep_vmasked_fill_47
  have keep_vmm_1_48 : MemoryAs s48 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame48 (by decide) keep_vmm_1_47
  have keep_vmm_2_48 : MemoryAs s48 "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))) :=
    memory_preserve frame48 (by decide) keep_vmm_2_47
  have keep_vmm_3_48 : MemoryAs s48 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame48 (by decide) keep_vmm_3_47
  have keep_vto_copy_6_48 : MemoryAs s48 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame48 (by decide) keep_vto_copy_6_47
  have keep_vcat_48 : MemoryAs s48 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) keep_vcat_47
  have keep_vsub_1_48 : MemoryAs s48 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame48 (by decide) words47
  refine ⟨s48, ⟨(((trace45).concat trace46).concat trace47).concat trace48, words48, keep_vmasked_fill_48, keep_vmm_1_48, keep_vmm_2_48, keep_vmm_3_48, keep_vto_copy_6_48, keep_vcat_48, keep_vsub_1_48⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s48.mem r i = s47.mem r i := frame48 r i (Or.inl (other "vmul_17" (by decide)))
    _ = s46.mem r i := frame47 r i (Or.inl (other "vsub_1" (by decide)))
    _ = s45.mem r i := frame46 r i (Or.inl (other "vmul_16" (by decide)))
    _ = s.mem r i := frame45 r i (Or.inl (other "vmul_15" (by decide)))

private theorem original_chunk4_part4 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r) (s : State Word)
    (words48 : MemoryAs s "vmul_17" 8192 (fun _ => bf plus16))
    (keep_vmasked_fill_48 : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (keep_vmm_1_48 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (keep_vmm_2_48 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (keep_vmm_3_48 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_vto_copy_6_48 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16))
    (keep_vcat_48 : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (keep_vsub_1_48 : MemoryAs s "vsub_1" 8192 (fun _ => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original49.surfaceBody ++
      original50.surfaceBody ++
      original51.surfaceBody) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s49, trace49, frame49, words49⟩ :=
    executeOriginal49Exact primitive b fit s keep_vmm_2_48
  have keep_vmasked_fill_49 : MemoryAs s49 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame49 (by decide) keep_vmasked_fill_48
  have keep_vmm_1_49 : MemoryAs s49 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame49 (by decide) keep_vmm_1_48
  have keep_vmm_3_49 : MemoryAs s49 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame49 (by decide) keep_vmm_3_48
  have keep_vto_copy_6_49 : MemoryAs s49 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vto_copy_6_48
  have keep_vcat_49 : MemoryAs s49 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vcat_48
  have keep_vsub_1_49 : MemoryAs s49 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) keep_vsub_1_48
  have keep_vmul_17_49 : MemoryAs s49 "vmul_17" 8192 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) words48
  obtain ⟨s50, trace50, frame50, words50⟩ :=
    executeOriginal50Exact primitive b fit s49 keep_vmul_17_49 words49
  have keep_vmasked_fill_50 : MemoryAs s50 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame50 (by decide) keep_vmasked_fill_49
  have keep_vmm_1_50 : MemoryAs s50 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame50 (by decide) keep_vmm_1_49
  have keep_vmm_3_50 : MemoryAs s50 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame50 (by decide) keep_vmm_3_49
  have keep_vto_copy_6_50 : MemoryAs s50 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vto_copy_6_49
  have keep_vcat_50 : MemoryAs s50 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vcat_49
  have keep_vsub_1_50 : MemoryAs s50 "vsub_1" 8192 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_vsub_1_49
  obtain ⟨s51, trace51, frame51, words51⟩ :=
    executeOriginal51Exact primitive b fit s50 keep_vsub_1_50 words50
  have keep_vmasked_fill_51 : MemoryAs s51 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame51 (by decide) keep_vmasked_fill_50
  have keep_vmm_1_51 : MemoryAs s51 "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame51 (by decide) keep_vmm_1_50
  have keep_vmm_3_51 : MemoryAs s51 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame51 (by decide) keep_vmm_3_50
  have keep_vto_copy_6_51 : MemoryAs s51 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame51 (by decide) keep_vto_copy_6_50
  have keep_vcat_51 : MemoryAs s51 "vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame51 (by decide) keep_vcat_50
  refine ⟨s51, ⟨((trace49).concat trace50).concat trace51, keep_vcat_51, words51, keep_vmasked_fill_51, keep_vmm_1_51, keep_vmm_3_51, keep_vto_copy_6_51⟩, ?_⟩
  intro r i fresh
  have other (name : RegionName) (written : name ∈ original_chunk4_writes) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ written)
  calc
    s51.mem r i = s50.mem r i := frame51 r i (Or.inl (other "vcat_1" (by decide)))
    _ = s49.mem r i := frame50 r i (Or.inl (other "vadd_5" (by decide)))
    _ = s.mem r i := frame49 r i (Or.inl (other "vmul_18" (by decide)))

theorem original_chunk4_with_frame (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ b r) (s : State Word)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, (Trace (model (witnessRest rest)) b
      (original38.surfaceBody ++
      original39.surfaceBody ++
      original40.surfaceBody ++
      original41.surfaceBody ++
      original42.surfaceBody ++
      original43.surfaceBody ++
      original44.surfaceBody ++
      original45.surfaceBody ++
      original46.surfaceBody ++
      original47.surfaceBody ++
      original48.surfaceBody ++
      original49.surfaceBody ++
      original50.surfaceBody ++
      original51.surfaceBody) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16)) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ original_chunk4_writes → t.mem r i = s.mem r i := by
  obtain ⟨after1, ⟨trace1, words41, keep_vmasked_fill_41, keep_vmm_1_41, keep_vmm_2_41, keep_vmm_3_41, keep_vto_copy_6_41, keep_vsub_41⟩, frame1⟩ :=
    original_chunk4_part1 rest b fit s mem_vmasked_fill mem_vmm_1 mem_vmm_2 mem_vmm_3 mem_vto_copy_6
  obtain ⟨after2, ⟨trace2, words44, keep_vmasked_fill_44, keep_vmm_1_44, keep_vmm_2_44, keep_vmm_3_44, keep_vto_copy_6_44⟩, frame2⟩ :=
    original_chunk4_part2 rest b fit after1 words41 keep_vmasked_fill_41 keep_vmm_1_41 keep_vmm_2_41 keep_vmm_3_41 keep_vto_copy_6_41 keep_vsub_41
  obtain ⟨after3, ⟨trace3, words48, keep_vmasked_fill_48, keep_vmm_1_48, keep_vmm_2_48, keep_vmm_3_48, keep_vto_copy_6_48, keep_vcat_48, keep_vsub_1_48⟩, frame3⟩ :=
    original_chunk4_part3 rest b fit after2 words44 keep_vmasked_fill_44 keep_vmm_1_44 keep_vmm_2_44 keep_vmm_3_44 keep_vto_copy_6_44
  obtain ⟨after4, ⟨trace4, keep_vcat_51, words51, keep_vmasked_fill_51, keep_vmm_1_51, keep_vmm_3_51, keep_vto_copy_6_51⟩, frame4⟩ :=
    original_chunk4_part4 rest b fit after3 words48 keep_vmasked_fill_48 keep_vmm_1_48 keep_vmm_2_48 keep_vmm_3_48 keep_vto_copy_6_48 keep_vcat_48 keep_vsub_1_48
  refine ⟨after4, ⟨?_, keep_vcat_51, words51, keep_vmasked_fill_51, keep_vmm_1_51, keep_vmm_3_51, keep_vto_copy_6_51⟩, ?_⟩
  · simpa only [List.append_assoc] using (trace1.concat (trace2.concat (trace3.concat (trace4))))
  · intro r i fresh
    calc
      after4.mem r i = after3.mem r i := frame4 r i fresh
      _ = after2.mem r i := frame3 r i fresh
      _ = after1.mem r i := frame2 r i fresh
      _ = s.mem r i := frame1 r i fresh

theorem original_chunk4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_2 : MemoryAs s "vmm_2" 81920 (fun a=>bf (initialLatent (decide (a%320<256)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original38.surfaceBody ++
      original39.surfaceBody ++
      original40.surfaceBody ++
      original41.surfaceBody ++
      original42.surfaceBody ++
      original43.surfaceBody ++
      original44.surfaceBody ++
      original45.surfaceBody ++
      original46.surfaceBody ++
      original47.surfaceBody ++
      original48.surfaceBody ++
      original49.surfaceBody ++
      original50.surfaceBody ++
      original51.surfaceBody) s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) := by
  have covered : original_chunk4_ports.all (fun p => decide (p ∈ regionSizes)) = Bool.true := by
    decide +kernel
  have cap (r : RegionName) (n : Nat) (mem : (r,n) ∈ original_chunk4_ports) : n ≤ b r := by
    exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) mem))
  obtain ⟨t, result, _⟩ := original_chunk4_with_frame rest b cap s
    mem_vmasked_fill mem_vmm_1 mem_vmm_2 mem_vmm_3 mem_vto_copy_6
  exact ⟨t,result⟩

#axiomsClean original_chunk4_with_frame

#axiomsClean original_chunk4

end
end VeriTile.Triton.FP.NonAbsorbWideScore
