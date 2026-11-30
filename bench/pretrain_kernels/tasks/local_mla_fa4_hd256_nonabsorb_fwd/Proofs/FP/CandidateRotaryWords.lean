import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.RotaryStages
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (runCandidate35 rest rows s).val "candidate_vmul_11" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate35]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_11" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.1]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32))=_
  rw [upstream_values.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate35
theorem stageWordsCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (runCandidate36 rest rows s).val "candidate_vmul_12" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate36]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_12" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean stageWordsCandidate36
theorem stageWordsCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (runCandidate38 rest rows s).val "candidate_vmul_13" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate38]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_13" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+193)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.1]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue one32))=_
  rw [upstream_values.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate38
theorem stageWordsCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_1" 524288 (fun a => bf (headLane Bool.true (decide (a%256=0))))) :
    MemoryAs (runCandidate39 rest rows s).val "candidate_vmul_14" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate39]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_14" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192<524288 := by omega
  have unused : ¬ ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*262144+i/32%128*2048+i/4096%8*256+i%32*2+192)%256=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals (projectionRest rest) _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean stageWordsCandidate39
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
