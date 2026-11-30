import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original3Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate3Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original11Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate11Words
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep05
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep06
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep07
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep13
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionStep14


namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ProjectionReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (region)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange TileShape.allIndices


theorem reference_query_scale (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 393216) (source : MemoryAs s "parameter2" 393216 (fun i=> fp (operands i))) :
    MemoryAs (runOriginal3 rest rows s).val "vmul_2" rows (fun i => fp (FP.mul .ieeeValue (operands i) inverse16)) := by
  intro i atResult
  simp only [runOriginal3]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "vmul_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.2.1]
  rfl

#axiomsClean reference_query_scale

theorem candidate_query_scale (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 393216) (source : MemoryAs s "parameter2" 393216 (fun i=> fp (operands i))) :
    MemoryAs (runCandidate3 rest rows s).val "candidate_vmul_2" rows (fun i => fp (FP.mul .ieeeValue (operands i) inverse16)) := by
  intro i atResult
  simp only [runCandidate3]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.2.1]
  rfl

#axiomsClean candidate_query_scale

theorem reference_query_cast (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 393216) (source : MemoryAs s "vmul_2" 393216 (fun i => fp (operands i))) :
    MemoryAs (runOriginal11 rest rows s).val "vto_copy_2" rows (fun i => bf (FP.cast .bf16 .ieeeValue (operands i))) := by
  intro i atResult
  simp only [runOriginal11]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "vto_copy_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rfl

#axiomsClean reference_query_cast

theorem candidate_query_cast (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 393216) (source : MemoryAs s "candidate_vmul_2" 393216 (fun i => fp (operands i))) :
    MemoryAs (runCandidate11 rest rows s).val "candidate_vto_copy_2" rows (fun i => bf (FP.cast .bf16 .ieeeValue (operands i))) := by
  intro i atResult
  simp only [runCandidate11]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rfl

#axiomsClean candidate_query_cast

theorem key_gain_scale (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 512) (source : MemoryAs s "parameter4" 512 (fun i => fp (operands i))) :
    MemoryAs (ProjectionStep05.evaluate scratch rest rows s).val (region scratch "vmul_4") rows (fun i => fp (FP.mul .ieeeValue (operands i) gammaScale)) := by
  intro i atResult
  simp only [ProjectionStep05.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_4") _ _ i atResult]
  dsimp only
  erw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.1]
  try rfl

#axiomsClean key_gain_scale

theorem key_gain_add (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 512) (source : MemoryAs s (region scratch "vmul_4") 512 (fun i => fp (operands i))) :
    MemoryAs (ProjectionStep06.evaluate scratch rest rows s).val (region scratch "vadd_1") rows (fun i => fp (FP.add .ieeeValue (operands i) one32)) := by
  intro i atResult
  simp only [ProjectionStep06.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vadd_1") _ _ i atResult]
  dsimp only
  erw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.1]
  try rfl

#axiomsClean key_gain_add

theorem key_head_scale (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 1048576) (source : MemoryAs s "parameter5" 1048576 (fun i => fp (operands i))) :
    MemoryAs (ProjectionStep07.evaluate scratch rest rows s).val (region scratch "vmul_5") rows (fun i => fp (FP.mul .ieeeValue (operands i) projectionScale)) := by
  intro i atResult
  simp only [ProjectionStep07.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_5") _ _ i atResult]
  dsimp only
  have index : i/512%2048*512+i%512=i := by
    have row : i/512 < 2048 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  erw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).1]
  try rfl

#axiomsClean key_head_scale

theorem key_gain_cast (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 512) (source : MemoryAs s (region scratch "vadd_1") 512 (fun i => fp (operands i))) :
    MemoryAs (ProjectionStep13.evaluate scratch rest rows s).val (region scratch "vto_copy_4") rows (fun i => bf (FP.cast .bf16 .ieeeValue (operands i))) := by
  intro i atResult
  simp only [ProjectionStep13.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vto_copy_4") _ _ i atResult]
  dsimp only
  erw [source i (by omega),read_fp]
  try rfl

#axiomsClean key_gain_cast

theorem key_head_cast (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (operands : Nat → FP.Value .fp32)
    (fit : rows ≤ 1048576) (source : MemoryAs s (region scratch "vmul_5") 1048576 (fun i => fp (operands i))) :
    MemoryAs (ProjectionStep14.evaluate scratch rest rows s).val (region scratch "vto_copy_5") rows (fun i => bf (FP.cast .bf16 .ieeeValue (operands i))) := by
  intro i atResult
  simp only [ProjectionStep14.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vto_copy_5") _ _ i atResult]
  dsimp only
  have index : i/512%2048*512+i%512=i := by
    have row : i/512 < 2048 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  erw [source i (by omega),read_fp]
  try rfl

#axiomsClean key_head_cast

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ProjectionReadback
