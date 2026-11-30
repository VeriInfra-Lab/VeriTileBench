import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.CandidateProbabilityWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf model witnessRest elementary read_fp canonical_fp32_load exact_exps
    causalOff newCausalWord runCandidate61 runCandidate62 runCandidate72 runCandidate73)
open VeriTile.Triton.FP.FA4MLA (softmaxValue softmaxValue_eval narrow32 maximum32 unnormalized negativeInfinity)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
  (probability weight denominator countWord activeCount)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15500000
attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

private def score (row lane : Fin 128) : FP.Value .fp32 :=
  if lane.val ≤ row.val then VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore else negativeInfinity

private theorem score_at (group : Fin 8) (row lane : Fin 128) :
    newCausalWord (group.val * 16384 + row.val * 128 + lane.val) = score row lane := by
  have rowLt := row.isLt
  have laneLt := lane.isLt
  have rowIndex : (group.val * 16384 + row.val * 128 + lane.val) / 128 % 128 = row.val := by omega
  have laneIndex : (group.val * 16384 + row.val * 128 + lane.val) % 128 = lane.val := by omega
  unfold newCausalWord causalOff score
  rw [rowIndex, laneIndex]
  by_cases active : lane.val ≤ row.val
  · have noMask : ¬ (row.val : Int) < (lane.val : Int) := by omega
    rw [decide_eq_false noMask, if_pos active]
    rfl
  · have mask : (row.val : Int) < (lane.val : Int) := by omega
    rw [decide_eq_true mask, if_neg active]
    rfl

private theorem row_peak (row : Fin 128) :
    (List.finRange 128).foldl (fun a lane => maximum32 a (score row lane)) negativeInfinity =
      VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore := by
  have first : maximum32 negativeInfinity (score row 0) = VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore := by
    change maximum32 negativeInfinity
      (if (0 : Nat) ≤ row.val then VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore else negativeInfinity) = VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
    rw [if_pos (Nat.zero_le _)]
    decide +kernel
  rw [List.finRange_succ, List.foldl_cons, first]
  apply FP.FA4MLA.foldl_fixed
  intro j _
  unfold score
  split <;> decide +kernel

private theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row lane : Fin 128) :
    unnormalized (elementary (witnessRest rest)) p (score row lane) VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore =
      store32 (weight row lane) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (score row lane) VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore)) = _
  unfold score local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.weight
  by_cases active : lane.val ≤ row.val
  · rw [if_pos active, if_pos active, show FP.sub .ieeeValue VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore = zero32 by decide +kernel]
    exact (exact_exps rest p).1
  · rw [if_neg active, if_neg active,
      show FP.sub .ieeeValue negativeInfinity VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore = negativeInfinity by decide +kernel]
    exact (exact_exps rest p).2.1

private theorem program_probability {rows : Nat} (rest : Algebra Word)
    (source : Values Word .real [rows, 128]) (row : Fin rows) (causalRow lane : Fin 128)
    (loads : ∀ j : Fin 128, source (row, j, PUnit.unit) = store32 (score causalRow j)) :
    softmaxValue (elementary (witnessRest rest)) source row (store32 (score causalRow lane)) =
      store32 (probability causalRow lane) := by
  have total := denominator rest (some .fp32) causalRow
  simp only [local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.numerator] at total
  rw [softmaxValue_eval (elementary (witnessRest rest)) source row (score causalRow) lane loads
    VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore (countWord (activeCount causalRow)) (row_peak causalRow)
    (by simpa only [numerator] using total), numerator]
  rfl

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
    MemoryAs (runCandidate61 (witnessRest rest) rows s).val "candidate_vsoftmax" rows
      (fun offset => fp (probability (query offset) (key offset))) := by
  intro offset inside
  simp only [runCandidate61]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact readback rest rows s "candidate_vmasked_fill_2" memory offset inside

theorem second_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (memory : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a => fp (newCausalWord a))) :
    MemoryAs (runCandidate72 (witnessRest rest) rows s).val "candidate_vsoftmax_1" rows
      (fun offset => fp (probability (query offset) (key offset))) := by
  intro offset inside
  simp only [runCandidate72]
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
    MemoryAs (runCandidate62 rest rows s).val "candidate_vto_copy_22" rows narrowed := by
  intro offset inside
  simp only [runCandidate62]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_22" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact cast_read rest s "candidate_vsoftmax" memory offset (inside.trans_le fits)

theorem second_narrowed (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 131072)
    (memory : MemoryAs s "candidate_vsoftmax_1" 131072 (fun offset => fp (probability (query offset) (key offset)))) :
    MemoryAs (runCandidate73 rest rows s).val "candidate_vto_copy_25" rows narrowed := by
  intro offset inside
  simp only [runCandidate73]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_25" _ _ offset inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  exact cast_read rest s "candidate_vsoftmax_1" memory offset (inside.trans_le fits)

/-- Removing the masked sink column preserves every ordinary probability. -/
theorem value_word (offset : Nat) : narrowed offset = bf (word offset) := rfl

#axiomsClean value_word
#axiomsClean first_words
#axiomsClean second_words
#axiomsClean first_narrowed
#axiomsClean second_narrowed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.CandidateProbabilityWords
