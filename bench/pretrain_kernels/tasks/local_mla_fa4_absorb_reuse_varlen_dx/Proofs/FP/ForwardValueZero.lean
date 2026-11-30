import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf arithmetic)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_varlen_dx.SegmentRowWords (probability)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive exact_narrow)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 40000000

private def timesZero {n : Nat} (row : Fin n) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (word row)) (FP.cast .fp32 .ieeeValue plus16)

private theorem first_0 : ∀ j : Fin 4,
    timesZero (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_4 : ∀ j : Fin 4,
    timesZero (⟨4 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_8 : ∀ j : Fin 4,
    timesZero (⟨8 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_12 : ∀ j : Fin 4,
    timesZero (⟨12 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_16 : ∀ j : Fin 4,
    timesZero (⟨16 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_20 : ∀ j : Fin 4,
    timesZero (⟨20 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_24 : ∀ j : Fin 4,
    timesZero (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_28 : ∀ j : Fin 4,
    timesZero (⟨28 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_32 : ∀ j : Fin 4,
    timesZero (⟨32 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_36 : ∀ j : Fin 4,
    timesZero (⟨36 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_40 : ∀ j : Fin 4,
    timesZero (⟨40 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_44 : ∀ j : Fin 4,
    timesZero (⟨44 + j.val, by have := j.isLt; omega⟩ : Fin 48) = zero32 := by
  decide +kernel

private theorem first_rows (row : Fin 48) : timesZero row = zero32 := by
  let col : Fin 4 := ⟨row.val % 4, Nat.mod_lt _ (by decide)⟩
  have active := row.isLt
  have cover : row.val / 4 < 12 := by omega
  interval_cases h : row.val / 4
  · have eq : (⟨0 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_0 col
  · have eq : (⟨4 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_4 col
  · have eq : (⟨8 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_8 col
  · have eq : (⟨12 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_12 col
  · have eq : (⟨16 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_16 col
  · have eq : (⟨20 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_20 col
  · have eq : (⟨24 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_24 col
  · have eq : (⟨28 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_28 col
  · have eq : (⟨32 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_32 col
  · have eq : (⟨36 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_36 col
  · have eq : (⟨40 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_40 col
  · have eq : (⟨44 + col.val, by have := col.isLt; omega⟩ : Fin 48) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ first_44 col

private theorem middle_0 : ∀ j : Fin 4,
    timesZero (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin 16) = zero32 := by
  decide +kernel

private theorem middle_4 : ∀ j : Fin 4,
    timesZero (⟨4 + j.val, by have := j.isLt; omega⟩ : Fin 16) = zero32 := by
  decide +kernel

private theorem middle_8 : ∀ j : Fin 4,
    timesZero (⟨8 + j.val, by have := j.isLt; omega⟩ : Fin 16) = zero32 := by
  decide +kernel

private theorem middle_12 : ∀ j : Fin 4,
    timesZero (⟨12 + j.val, by have := j.isLt; omega⟩ : Fin 16) = zero32 := by
  decide +kernel

private theorem middle_rows (row : Fin 16) : timesZero row = zero32 := by
  let col : Fin 4 := ⟨row.val % 4, Nat.mod_lt _ (by decide)⟩
  have active := row.isLt
  have cover : row.val / 4 < 4 := by omega
  interval_cases h : row.val / 4
  · have eq : (⟨0 + col.val, by have := col.isLt; omega⟩ : Fin 16) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ middle_0 col
  · have eq : (⟨4 + col.val, by have := col.isLt; omega⟩ : Fin 16) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ middle_4 col
  · have eq : (⟨8 + col.val, by have := col.isLt; omega⟩ : Fin 16) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ middle_8 col
  · have eq : (⟨12 + col.val, by have := col.isLt; omega⟩ : Fin 16) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ middle_12 col

private theorem last_0 : ∀ j : Fin 4,
    timesZero (⟨0 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_4 : ∀ j : Fin 4,
    timesZero (⟨4 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_8 : ∀ j : Fin 4,
    timesZero (⟨8 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_12 : ∀ j : Fin 4,
    timesZero (⟨12 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_16 : ∀ j : Fin 4,
    timesZero (⟨16 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_20 : ∀ j : Fin 4,
    timesZero (⟨20 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_24 : ∀ j : Fin 4,
    timesZero (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_28 : ∀ j : Fin 4,
    timesZero (⟨28 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_32 : ∀ j : Fin 4,
    timesZero (⟨32 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_36 : ∀ j : Fin 4,
    timesZero (⟨36 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_40 : ∀ j : Fin 4,
    timesZero (⟨40 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_44 : ∀ j : Fin 4,
    timesZero (⟨44 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_48 : ∀ j : Fin 4,
    timesZero (⟨48 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_52 : ∀ j : Fin 4,
    timesZero (⟨52 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_56 : ∀ j : Fin 4,
    timesZero (⟨56 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_60 : ∀ j : Fin 4,
    timesZero (⟨60 + j.val, by have := j.isLt; omega⟩ : Fin 64) = zero32 := by
  decide +kernel

private theorem last_rows (row : Fin 64) : timesZero row = zero32 := by
  let col : Fin 4 := ⟨row.val % 4, Nat.mod_lt _ (by decide)⟩
  have active := row.isLt
  have cover : row.val / 4 < 16 := by omega
  interval_cases h : row.val / 4
  · have eq : (⟨0 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_0 col
  · have eq : (⟨4 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_4 col
  · have eq : (⟨8 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_8 col
  · have eq : (⟨12 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_12 col
  · have eq : (⟨16 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_16 col
  · have eq : (⟨20 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_20 col
  · have eq : (⟨24 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_24 col
  · have eq : (⟨28 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_28 col
  · have eq : (⟨32 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_32 col
  · have eq : (⟨36 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_36 col
  · have eq : (⟨40 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_40 col
  · have eq : (⟨44 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_44 col
  · have eq : (⟨48 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_48 col
  · have eq : (⟨52 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_52 col
  · have eq : (⟨56 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_56 col
  · have eq : (⟨60 + col.val, by have := col.isLt; omega⟩ : Fin 64) = row := by
      apply Fin.ext
      dsimp [col]
      omega
    exact eq ▸ last_60 col

theorem zero_left (seg : Segment) (row : Fin (width seg)) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (word row)) (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  cases seg
  · exact first_rows row
  · exact middle_rows row
  · exact last_rows row

#axiomsClean zero_left

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueWords
