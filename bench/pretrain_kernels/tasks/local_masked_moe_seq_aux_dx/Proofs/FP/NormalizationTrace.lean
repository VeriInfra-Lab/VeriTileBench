import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.NaNStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortWitness

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Normalize

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

structure Regions where
  sigmoid : RegionName
  summed : RegionName
  denominator : RegionName
  normalized : RegionName
  nan : RegionName
  flags : RegionName
  filtered : RegionName

def originalRegions : Regions :=
  ⟨"vsigmoid", "vsum_1", "vadd", "vdiv", "literal_nan", "visnan", "vwhere"⟩

def candidateRegions : Regions :=
  ⟨"candidate_vsigmoid", "candidate_vsum_1", "candidate_vadd", "candidate_vdiv",
    "candidate_literal_nan", "candidate_visnan", "candidate_vwhere"⟩

structure Fits (d : Regions) (bounds : RegionName → Nat) : Prop where
  sigmoid : 512 ≤ bounds d.sigmoid
  summed : 32 ≤ bounds d.summed
  denominator : 32 ≤ bounds d.denominator
  normalized : 512 ≤ bounds d.normalized
  nan : 1 ≤ bounds d.nan
  flags : 512 ≤ bounds d.flags
  filtered : 512 ≤ bounds d.filtered
  sum_keeps_sigmoid : d.sigmoid ≠ d.summed
  denominator_keeps_sigmoid : d.sigmoid ≠ d.denominator
  flags_keep_normalized : d.normalized ≠ d.flags
  filter_keeps_normalized : d.normalized ≠ d.filtered
  norm_keeps_denominator : d.denominator ≠ d.normalized
  flags_keep_denominator : d.denominator ≠ d.flags
  filter_keeps_denominator : d.denominator ≠ d.filtered

def denominatorAt (row : Nat) : FP.Value .fp32 :=
  VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness.normalizer
    (sigmoidRow (decide (row = 29)))

def code (d : Regions) : List ComputeStmt :=
  (rowSumSource 32 d.sigmoid d.summed).surfaceBody ++
    (denominatorSource 32 d.summed d.denominator).surfaceBody ++
      (normalizationSource 512 d.sigmoid d.denominator d.normalized).surfaceBody ++
        (isNaNSource 512 d.normalized d.flags).surfaceBody ++
          (filterSource 512 d.nan d.normalized d.flags d.filtered).surfaceBody

theorem original_source : code originalRegions =
    original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++
      original7.surfaceBody ++ original8.surfaceBody := rfl

theorem candidate_source : code candidateRegions =
    candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody ++
      candidate7.surfaceBody ++ candidate8.surfaceBody := rfl

private theorem sigmoid_at_offset (off : Nat) :
    witnessSigmoid off = (sigmoidRow (Sort.lastRow off)).getD (Sort.laneOf off).val
      VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness.zero := by
  simpa only [Sort.lastRow, Sort.laneOf, Nat.div_add_mod'] using witness_sigmoid_row (off / 16) (Sort.laneOf off)

theorem execute (rest : Algebra Word) (d : Regions) (bounds : RegionName → Nat) (fit : Fits d bounds)
    (s : State Word)
    (sigmoids : ∀ off < 512, s.mem d.sigmoid off = Cell.mk .real (store32 (witnessSigmoid off))) :
    ∃ t, Trace (model rest) bounds (code d) s t ∧
      (∀ i : Fin 512, t.mem d.filtered i.val = Cell.mk .real (Sort.scores i)) ∧
      (∀ i : Fin 512, t.mem d.normalized i.val = Cell.mk .real (Sort.scores i)) ∧
      (∀ row < 32, t.mem d.denominator row = Cell.mk .real (store32 (denominatorAt row))) ∧
      (∀ (region : RegionName) off, (region ≠ d.summed ∨ 32 ≤ off) →
        (region ≠ d.denominator ∨ 32 ≤ off) → (region ≠ d.normalized ∨ 512 ≤ off) →
        (region ≠ d.flags ∨ 512 ≤ off) → (region ≠ d.filtered ∨ 512 ≤ off) →
        t.mem region off = s.mem region off) := by
  let summed := rowSumRun rest 32 d.sigmoid d.summed s
  let denom := denominatorRun rest 32 d.summed d.denominator summed.val
  let norm := normalizationRun rest 512 d.sigmoid d.denominator d.normalized denom.val
  let flags := isNaNRun rest 512 d.normalized d.flags norm.val
  let result := filterRun rest 512 d.nan d.normalized d.flags d.filtered flags.val

  have sumTrace : Trace (model rest) bounds (rowSumSource 32 d.sigmoid d.summed).surfaceBody s summed.val :=
    ⟨summed.property, rowSum_safe rest 32 d.sigmoid d.summed bounds fit.sigmoid fit.summed s⟩
  have denomTrace : Trace (model rest) bounds
      (denominatorSource 32 d.summed d.denominator).surfaceBody summed.val denom.val :=
    ⟨denom.property, denominator_safe rest 32 d.summed d.denominator bounds
      fit.summed fit.denominator summed.val⟩
  have normTrace : Trace (model rest) bounds
      (normalizationSource 512 d.sigmoid d.denominator d.normalized).surfaceBody denom.val norm.val :=
    ⟨norm.property, normalization_safe rest 512 d.sigmoid d.denominator d.normalized bounds
      fit.sigmoid fit.denominator fit.normalized denom.val⟩
  have flagTrace : Trace (model rest) bounds (isNaNSource 512 d.normalized d.flags).surfaceBody norm.val flags.val :=
    ⟨flags.property, isnan_safe rest 512 d.normalized d.flags bounds fit.normalized fit.flags norm.val⟩
  have resultTrace : Trace (model rest) bounds
      (filterSource 512 d.nan d.normalized d.flags d.filtered).surfaceBody flags.val result.val :=
    ⟨result.property, filter_safe rest 512 d.nan d.normalized d.flags d.filtered bounds
      fit.nan fit.normalized fit.flags fit.filtered flags.val⟩
  have summedCells (row : Nat) (inside : row < 32) :
      summed.val.mem d.summed row = Cell.mk .real (store32 (orderedRowSum row witnessSigmoid)) :=
    rowSum_values rest 32 d.sigmoid d.summed s witnessSigmoid sigmoids row inside
  have denomCells (row : Nat) (inside : row < 32) :
      denom.val.mem d.denominator row =
        Cell.mk .real (store32 (denominatorAt row)) := by
    simpa only [ordered_normalizer, denominatorAt] using
      denominator_values rest 32 d.summed d.denominator summed.val
        (fun row => orderedRowSum row witnessSigmoid) row inside (summedCells row inside)
  have normCells (off : Nat) (inside : off < 512) :
      norm.val.mem d.normalized off = Cell.mk .real (store32 (scoreAt (Sort.lastRow off) (Sort.laneOf off))) := by
    have row : off / 16 < 32 := by omega
    have top : denom.val.mem d.sigmoid off = Cell.mk .real (store32 (witnessSigmoid off)) :=
      (denominator_frame rest 32 d.summed d.denominator summed.val _ _ (Or.inl fit.denominator_keeps_sigmoid)).trans
        ((rowSum_frame rest 32 d.sigmoid d.summed s _ _ (Or.inl fit.sum_keeps_sigmoid)).trans (sigmoids off inside))
    have h := normalization_values rest 512 d.sigmoid d.denominator d.normalized denom.val (Nat.le_refl _)
      off inside (witnessSigmoid off) _ top (denomCells _ row)
    simpa only [scoreAt, Sort.lastRow, sigmoid_at_offset, denominatorAt] using h
  have flagCells (off : Nat) (inside : off < 512) :
      flags.val.mem d.flags off = Cell.mk .bool Bool.false := by
    simpa only [score_is_finite, Bool.not_true] using
      isnan_values rest 512 d.normalized d.flags norm.val (Nat.le_refl _)
        off inside _ (normCells off inside)
  have still (i : Fin 512) :
      flags.val.mem d.normalized i.val = Cell.mk .real (Sort.scores i) :=
    (isnan_frame rest 512 d.normalized d.flags norm.val _ _ (Or.inl fit.flags_keep_normalized)).trans
      (normCells i.val i.isLt)
  refine ⟨result.val, sumTrace.concat (denomTrace.concat (normTrace.concat (flagTrace.concat resultTrace))),
     ?_, ?_, ?_, ?_⟩
  · intro i
    exact filter_finite rest 512 d.nan d.normalized d.flags d.filtered flags.val (Nat.le_refl _)
      i.val i.isLt _ (still i) (flagCells i.val i.isLt)
  · intro i
    exact (filter_frame rest 512 d.nan d.normalized d.flags d.filtered flags.val _ _
      (Or.inl fit.filter_keeps_normalized)).trans (still i)
  · intro row inside
    exact (filter_frame rest 512 d.nan d.normalized d.flags d.filtered flags.val _ _
      (Or.inl fit.filter_keeps_denominator)).trans
        ((isnan_frame rest 512 d.normalized d.flags norm.val _ _
          (Or.inl fit.flags_keep_denominator)).trans
          ((normalization_frame rest 512 d.sigmoid d.denominator d.normalized denom.val _ _
            (Or.inl fit.norm_keeps_denominator)).trans (denomCells row inside)))
  · intro region off outsideSum outsideDenom outsideNorm outsideFlags outsideFilter
    exact (filter_frame rest 512 d.nan d.normalized d.flags d.filtered flags.val region off outsideFilter).trans
      ((isnan_frame rest 512 d.normalized d.flags norm.val region off outsideFlags).trans
        ((normalization_frame rest 512 d.sigmoid d.denominator d.normalized denom.val region off outsideNorm).trans
          ((denominator_frame rest 32 d.summed d.denominator summed.val region off outsideDenom).trans
            (rowSum_frame rest 32 d.sigmoid d.summed s region off outsideSum))))

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean execute

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Normalize
