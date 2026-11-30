import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngles

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngleCode
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 45000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def frequency (column : Fin 32) : FP.Value .fp32 :=
  FP.div .ieeeValue one32 (AngleWords.power column)

def angle (row : Fin 128) (column : Fin 32) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.round .fp32 .ieeeValue (row.val : Rat)) (frequency column)

theorem finite : ∀ (row : Fin 128) (column : Fin 32),
    (angle row column).toRat?.isSome = Bool.true := by
  decide +kernel

def word (i : Nat) : FP.Value .fp32 :=
  angle ⟨i / 32 % 128, Nat.mod_lt _ (by decide)⟩ ⟨i % 32, Nat.mod_lt _ (by decide)⟩

theorem word_finite (i : Nat) : ∃ q, (word i).toRat? = some q :=
  Option.isSome_iff_exists.mp (finite _ _)

theorem readback (rest : Algebra Word) (s : State Word)
    (frequencyWords : OriginLanes s "candidate_vmul_17" frequency) :
    MemoryAs (Angle.evaluate (primitive rest) 4096 s).val "candidate_vmul_18" 4096
      (fun i => fp (word i)) := by
  intro i live
  simp only [Angle.evaluate]
  rw [dense_at 4096 "candidate_vmul_18" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  let lane : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  have v : s.mem "candidate_vmul_17" (i % 32) = fp (frequency lane) := frequencyWords lane
  rw [v, read_fp]
  rfl

#axiomsClean finite
#axiomsClean word_finite
#axiomsClean readback
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngles

