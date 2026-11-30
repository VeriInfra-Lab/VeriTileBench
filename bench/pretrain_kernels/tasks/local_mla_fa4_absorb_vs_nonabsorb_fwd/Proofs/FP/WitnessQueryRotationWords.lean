import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep38
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep39
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep40
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep41
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep42
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep43
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotaryStep44

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessQueryRotation

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32 zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (bounds region write_frame keep bind_trace)
open NormalizationWords

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem words38 (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s (region scratch "vmm_1") 393216 (fun a => bf (FPWitness.queryHead (decide (a%192=0))))) :
    MemoryAs (QueryRotaryStep38.evaluate scratch stem rest rows s).val (region scratch "vmul_11") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [QueryRotaryStep38.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_11") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)%192=0) := by omega
  change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
    ((model rest).binary none .bf16 .mul
      ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)).read .bf16)
      ((model rest).cast none .real .bf16 ((model rest).literal none .real 1.0)))) = _
  have input : ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)).read .bf16) = store16 plus16 := by
    rw [in0 _ addr,read_bf,decide_eq_false unused]
    rfl
  have constant : (model rest).literal none .real 1.0 =
      VeriTile.Triton.FP.PermutePair.store32 one32 := (mapped_literals rest none).2.2.1
  rw [input,constant]
  have product : FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32) = plus16 := by
    decide +kernel
  exact congrArg bf product


theorem words39 (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s (region scratch "vmm_1") 393216 (fun a => bf (FPWitness.queryHead (decide (a%192=0))))) :
    MemoryAs (QueryRotaryStep39.evaluate scratch stem rest rows s).val (region scratch "vmul_12") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [QueryRotaryStep39.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_12") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0) := by omega
  change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
    ((model rest).binary none .bf16 .mul
      ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)).read .bf16)
      ((model rest).cast none .real .bf16 ((model rest).literal none .real 0.0)))) = _
  have input : ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)).read .bf16) = store16 plus16 := by
    rw [in0 _ addr,read_bf,decide_eq_false unused]
    rfl
  have constant : (model rest).literal none .real 0.0 =
      VeriTile.Triton.FP.PermutePair.store32 zero32 := (mapped_literals rest none).2.2.2.2.2.2.2.2.2
  rw [input,constant]
  have product : FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32) = plus16 := by
    decide +kernel
  exact congrArg bf product


theorem words41 (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s (region scratch "vmm_1") 393216 (fun a => bf (FPWitness.queryHead (decide (a%192=0))))) :
    MemoryAs (QueryRotaryStep41.evaluate scratch stem rest rows s).val (region scratch "vmul_13") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [QueryRotaryStep41.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_13") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0) := by omega
  change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
    ((model rest).binary none .bf16 .mul
      ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)).read .bf16)
      ((model rest).cast none .real .bf16 ((model rest).literal none .real 1.0)))) = _
  have input : ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)).read .bf16) = store16 plus16 := by
    rw [in0 _ addr,read_bf,decide_eq_false unused]
    rfl
  have constant : (model rest).literal none .real 1.0 =
      VeriTile.Triton.FP.PermutePair.store32 one32 := (mapped_literals rest none).2.2.1
  rw [input,constant]
  have product : FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32) = plus16 := by
    decide +kernel
  exact congrArg bf product


theorem words42 (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s (region scratch "vmm_1") 393216 (fun a => bf (FPWitness.queryHead (decide (a%192=0))))) :
    MemoryAs (QueryRotaryStep42.evaluate scratch stem rest rows s).val (region scratch "vmul_14") rows (fun _ => bf plus16) := by
  intro i inside
  simp only [QueryRotaryStep42.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_14") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)%192=0) := by omega
  change Cell.mk .bf16 ((model rest).cast none .bf16 .bf16
    ((model rest).binary none .bf16 .mul
      ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)).read .bf16)
      ((model rest).cast none .real .bf16 ((model rest).literal none .real 0.0)))) = _
  have input : ((s.mem (region scratch "vmm_1") (i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+128)).read .bf16) = store16 plus16 := by
    rw [in0 _ addr,read_bf,decide_eq_false unused]
    rfl
  have constant : (model rest).literal none .real 0.0 =
      VeriTile.Triton.FP.PermutePair.store32 zero32 := (mapped_literals rest none).2.2.2.2.2.2.2.2.2
  rw [input,constant]
  have product : FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32) = plus16 := by
    decide +kernel
  exact congrArg bf product


#axiomsClean words38
#axiomsClean words39
#axiomsClean words41
#axiomsClean words42

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessQueryRotation
