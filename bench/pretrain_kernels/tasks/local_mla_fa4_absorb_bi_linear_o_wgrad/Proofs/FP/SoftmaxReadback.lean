import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage62
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage63
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage77
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage78

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SoftmaxReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf model newCausalWord witnessRest elementary read_fp canonical_fp32_load)
open VeriTile.Triton.FP.FA4MLA (softmaxValue narrow32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open CausalProbability (probability program_probability score score_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false

def query (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩

def key (i : Nat) : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩

private def group (i : Nat) : Fin 8 := ⟨i / 16384 % 8, Nat.mod_lt _ (by decide)⟩

private def index (offset lane : Nat) : Nat :=
  offset / 16384 % 8 * 16384 + offset / 128 % 128 * 128 + lane % 128

private def values (rows : Nat) (s : State Word) (region : RegionName) : Values Word .real [rows,128] :=
  fun i => (s.mem region (index i.1.val i.2.1.val)).read .real

private theorem load (s : State Word) (region : RegionName)
    (memory : MemoryAs s region 131072 (fun a => fp (newCausalWord a))) (offset : Nat) (lane : Fin 128) :
    (s.mem region (index offset lane.val)).read .real = store32 (score (query offset) lane) := by
  have ltGroup := (group offset).isLt
  have ltQuery := (query offset).isLt
  have ltLane := lane.isLt
  have bounded : index offset lane.val < 131072 := by
    change (group offset).val * 16384 + (query offset).val * 128 + lane.val % 128 < 131072
    omega
  rw [memory _ bounded, read_fp]
  change store32 (newCausalWord ((group offset).val * 16384 + (query offset).val * 128 + lane.val % 128)) = _
  rw [Nat.mod_eq_of_lt ltLane, score_at]

private theorem readback (rest : Algebra Word) (rows : Nat) (s : State Word) (region : RegionName)
    (memory : MemoryAs s region 131072 (fun a => fp (newCausalWord a))) (offset : Nat) (inside : offset < rows) :
    Cell.mk .real (softmaxValue (elementary (witnessRest rest)) (values rows s region) ⟨offset,inside⟩
      ((s.mem region (index offset offset)).read .real)) =
      fp (probability (query offset) (key offset)) := by
  have selected := load s region memory offset (key offset)
  have address : index offset (key offset).val = index offset offset := by
    simp [index,key,Nat.mod_mod]
  rw [address] at selected
  rw [selected]
  exact congrArg (Cell.mk .real) (program_probability rest (values rows s region)
    ⟨offset,inside⟩ (query offset) (key offset) (fun lane => load s region memory offset lane))

theorem first_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (memory : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a))) :
    MemoryAs (ScoreStage62.evaluate (witnessRest rest) rows s).val "candidate_vsoftmax" rows
      (fun offset => fp (probability (query offset) (key offset))) := by
  intro offset inside
  simp only [ScoreStage62.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact readback rest rows s "candidate_vmasked_fill_2" memory offset inside

theorem second_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (memory : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a => fp (newCausalWord a))) :
    MemoryAs (SecondStage77.evaluate (witnessRest rest) rows s).val "candidate_vsoftmax_1" rows
      (fun offset => fp (probability (query offset) (key offset))) := by
  intro offset inside
  simp only [SecondStage77.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact readback rest rows s "candidate_vmasked_fill_3" memory offset inside

def narrowed (offset : Nat) : Cell Word :=
  bf (FP.cast .bf16 .ieeeValue (probability (query offset) (key offset)))

private theorem packed_inverse (offset : Nat) (inside : offset < 131072) : index offset offset = offset := by
  unfold index
  omega

private theorem cast_read (rest : Algebra Word) (s : State Word) (source : RegionName)
    (memory : MemoryAs s source 131072 (fun offset => fp (probability (query offset) (key offset))))
    (offset : Nat) (inside : offset < 131072) :
    Cell.mk .bf16 ((model rest).cast none .real .bf16
      ((s.mem source (index offset offset)).read .real)) = narrowed offset := by
  rw [packed_inverse offset inside, memory offset inside, read_fp]
  exact congrArg (Cell.mk .bf16) (narrow32 (elementary rest) none (probability (query offset) (key offset)))

theorem first_narrowed (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 131072)
    (memory : MemoryAs s "candidate_vsoftmax" 131072 (fun offset => fp (probability (query offset) (key offset)))) :
    MemoryAs (ScoreStage63.evaluate rest rows s).val "candidate_vto_copy_24" rows narrowed := by
  intro offset inside
  simp only [ScoreStage63.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact cast_read rest s "candidate_vsoftmax" memory offset (inside.trans_le fits)

theorem second_narrowed (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 131072)
    (memory : MemoryAs s "candidate_vsoftmax_1" 131072 (fun offset => fp (probability (query offset) (key offset)))) :
    MemoryAs (SecondStage78.evaluate rest rows s).val "candidate_vto_copy_29" rows narrowed := by
  intro offset inside
  simp only [SecondStage78.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_29" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact cast_read rest s "candidate_vsoftmax_1" memory offset (inside.trans_le fits)

#axiomsClean first_words
#axiomsClean second_words
#axiomsClean first_narrowed
#axiomsClean second_narrowed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SoftmaxReadback
