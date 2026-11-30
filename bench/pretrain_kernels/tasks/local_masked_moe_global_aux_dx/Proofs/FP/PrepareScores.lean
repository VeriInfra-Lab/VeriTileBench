import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.WidenedInput
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RowSum
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.NormalizerStages
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.NaNFilter
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortWitness

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.PrepareScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (arithmeticModel load_fp32 cast_real_identity)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CounterexampleInputs (model)
open CounterexampleWords (F32 sigmoid sum16 shifted)
open NumericStages
open SortWitness (laneOf scoreAt shiftedRow)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

structure Regions where
  widened : RegionName
  sigmoid : RegionName
  summed : RegionName
  denominator : RegionName
  normalized : RegionName
  literalNaN : RegionName
  flags : RegionName
  clean : RegionName

structure Registers where
  widen : String
  sigmoid : String
  sum : String
  denominator : String
  div : String
  flags : String
  filter : String

def code (r : Registers) (d : Regions) : List ComputeStmt :=
  castSource r.widen 512 d.widened ++
  sigmoidSource r.sigmoid 512 d.widened d.sigmoid ++
  rowSumSource r.sum 32 d.sigmoid d.summed ++
  denominatorSource r.denominator 32 d.summed d.denominator ++
  normalizationSource r.div 512 d.sigmoid d.denominator d.normalized ++
  isNaNSource r.flags 512 d.normalized d.flags ++
  filterSource r.filter 512 d.literalNaN d.normalized d.flags d.clean

def writes (d : Regions) : List Window :=
  [(d.widened, 512), (d.sigmoid, 512), (d.summed, 32), (d.denominator, 32),
    (d.normalized, 512), (d.flags, 512), (d.clean, 512)]

structure Fits (d : Regions) (b : RegionName → Nat) : Prop where
  input : 512 ≤ b "input0"
  widened : 512 ≤ b d.widened
  sigmoid : 512 ≤ b d.sigmoid
  summed : 32 ≤ b d.summed
  denominator : 32 ≤ b d.denominator
  normalized : 512 ≤ b d.normalized
  literalNaN : 1 ≤ b d.literalNaN
  flags : 512 ≤ b d.flags
  clean : 512 ≤ b d.clean
  sumPreservesSigmoid : d.sigmoid ≠ d.summed
  denomPreservesSigmoid : d.sigmoid ≠ d.denominator
  divPreservesSigmoid : d.sigmoid ≠ d.normalized
  flagsPreserveSigmoid : d.sigmoid ≠ d.flags
  filterPreservesSigmoid : d.sigmoid ≠ d.clean
  flagsPreserveNormalized : d.normalized ≠ d.flags
  filterPreservesNormalized : d.normalized ≠ d.clean
  divPreservesDenom : d.denominator ≠ d.normalized
  flagsPreserveDenom : d.denominator ≠ d.flags
  filterPreservesDenom : d.denominator ≠ d.clean

def denominatorAt (row : Nat) : F32 :=
  FP.add .ieeeValue (sum16 (sigmoid row)) epsilon

private theorem ordered_sum (row : Nat) :
    orderedRowSum row witnessSigmoid = sum16 (sigmoid row) := by
  have address (i : Fin 16) :
      witnessSigmoid (row * 16 + i.val) = sigmoid row i.val := by
    unfold witnessSigmoid
    have h := i.isLt
    rw [show (row * 16 + i.val) / 16 = row by omega]
    rw [show (row * 16 + i.val) % 16 = i.val by omega]
  unfold orderedRowSum sum16
  rw [← List.map_coe_finRange_eq_range, List.foldl_map]
  simp only [address]

private theorem score_eq (off : Nat) :
    FP.div .ieeeValue (witnessSigmoid off) (denominatorAt (off / 16)) =
      scoreAt (shiftedRow off) (laneOf off) := by
  simp only [witnessSigmoid, denominatorAt, scoreAt, shiftedRow, laneOf]
  rw [show sigmoid (off / 16) = sigmoid (SortWitness.representative (shifted (off / 16))) by
    funext expert
    exact SortWitness.sigmoid_pattern _ _]
  rfl

private theorem finite_score (shifted : Bool) (lane : Fin 16) :
    FP.eq .ieeeValue (scoreAt shifted lane) (scoreAt shifted lane) = Bool.true := by
  have all : ∀ i : Fin 16, FP.eq .ieeeValue (scoreAt shifted i) (scoreAt shifted i) = Bool.true := by
    cases shifted <;> decide +kernel
  exact all lane

theorem prepare_scores (rest : Algebra Word) (r : Registers) (d : Regions)
    (b : RegionName → Nat) (fit : Fits d b) (s : State Word)
    (raw : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i))) :
    ∃ t, Trace (model rest) b (code r d) s t ∧ Frames (writes d) s t ∧
      (∀ i : Fin 512, t.mem d.clean i.val = Cell.mk .real (SortWitness.scores i)) ∧
      (∀ i : Fin 512, t.mem d.normalized i.val = Cell.mk .real (SortWitness.scores i)) ∧
      (∀ i < 512, t.mem d.sigmoid i = Cell.mk .real (store32 (witnessSigmoid i))) ∧
      (∀ row < 32, t.mem d.denominator row = Cell.mk .real (store32 (denominatorAt row))) := by
  let widened := castRun r.widen rest 512 d.widened s
  let sigmoid := sigmoidRun r.sigmoid (arithmeticModel rest) 512 d.widened d.sigmoid widened.val
  let summed := rowSumRun r.sum rest 32 d.sigmoid d.summed sigmoid.val
  let denom := denominatorRun r.denominator rest 32 d.summed d.denominator summed.val
  let norm := normalizationRun r.div rest 512 d.sigmoid d.denominator d.normalized denom.val
  let flags := isNaNRun r.flags rest 512 d.normalized d.flags norm.val
  let result := filterRun r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val
  have castTrace : Trace (model rest) b (castSource r.widen 512 d.widened) s widened.val :=
    ⟨widened.property, cast_run_safe r.widen rest 512 d.widened b fit.input fit.widened s⟩
  have sigmoidTrace : Trace (model rest) b (sigmoidSource r.sigmoid 512 d.widened d.sigmoid)
      widened.val sigmoid.val := ⟨sigmoid.property, sigmoid_run_safe r.sigmoid (arithmeticModel rest)
        512 d.widened d.sigmoid b fit.widened fit.sigmoid widened.val⟩
  have sumTrace : Trace (model rest) b (rowSumSource r.sum 32 d.sigmoid d.summed) sigmoid.val summed.val :=
    ⟨summed.property, rowSum_safe r.sum rest 32 d.sigmoid d.summed b fit.sigmoid fit.summed sigmoid.val⟩
  have denomTrace : Trace (model rest) b (denominatorSource r.denominator 32 d.summed d.denominator)
      summed.val denom.val := ⟨denom.property, denominator_safe r.denominator rest 32 d.summed
        d.denominator b fit.summed fit.denominator summed.val⟩
  have normTrace : Trace (model rest) b (normalizationSource r.div 512 d.sigmoid d.denominator d.normalized)
      denom.val norm.val := ⟨norm.property, normalization_safe r.div rest 512 d.sigmoid d.denominator
        d.normalized b fit.sigmoid fit.denominator fit.normalized denom.val⟩
  have flagTrace : Trace (model rest) b (isNaNSource r.flags 512 d.normalized d.flags) norm.val flags.val :=
    ⟨flags.property, isnan_safe r.flags rest 512 d.normalized d.flags b fit.normalized fit.flags norm.val⟩
  have filterTrace : Trace (model rest) b (filterSource r.filter 512 d.literalNaN d.normalized d.flags d.clean)
      flags.val result.val := ⟨result.property, filter_safe r.filter rest 512 d.literalNaN d.normalized
        d.flags d.clean b fit.literalNaN fit.normalized fit.flags fit.clean flags.val⟩
  have sigmoids := sigmoid_values r.sigmoid (arithmeticModel rest) 512 d.widened d.sigmoid widened.val
    (Nat.le_refl _) (load_fp32 rest) (cast_real_identity rest)
    (cast_values r.widen rest 512 d.widened s (Nat.le_refl _) raw)
  have summedCells (row : Nat) (inside : row < 32) :
      summed.val.mem d.summed row = Cell.mk .real (store32 (orderedRowSum row witnessSigmoid)) :=
    rowSum_values r.sum rest 32 d.sigmoid d.summed sigmoid.val witnessSigmoid sigmoids row inside
  have denomCells (row : Nat) (inside : row < 32) :
      denom.val.mem d.denominator row = Cell.mk .real (store32 (denominatorAt row)) := by
    simpa only [ordered_sum, denominatorAt] using denominator_values r.denominator rest 32 d.summed
      d.denominator summed.val (fun row => orderedRowSum row witnessSigmoid) row inside (summedCells row inside)
  have normCells (off : Nat) (inside : off < 512) :
      norm.val.mem d.normalized off = Cell.mk .real (store32 (scoreAt (shiftedRow off) (laneOf off))) := by
    have top : denom.val.mem d.sigmoid off = Cell.mk .real (store32 (witnessSigmoid off)) :=
      (denominator_frame r.denominator rest 32 d.summed d.denominator summed.val _ _
        (Or.inl fit.denomPreservesSigmoid)).trans
        ((rowSum_frame r.sum rest 32 d.sigmoid d.summed sigmoid.val _ _
          (Or.inl fit.sumPreservesSigmoid)).trans (sigmoids off inside))
    simpa only [score_eq] using normalization_values r.div rest 512 d.sigmoid d.denominator
      d.normalized denom.val (Nat.le_refl _) off inside _ _ top (denomCells _ (by omega))
  have flagCells (off : Nat) (inside : off < 512) :
      flags.val.mem d.flags off = Cell.mk .bool Bool.false := by
    simpa only [finite_score, Bool.not_true] using
      isnan_values r.flags rest 512 d.normalized d.flags norm.val (Nat.le_refl _) off inside _ (normCells off inside)
  have still (i : Fin 512) : flags.val.mem d.normalized i.val = Cell.mk .real (SortWitness.scores i) :=
    (isnan_frame r.flags rest 512 d.normalized d.flags norm.val _ _
      (Or.inl fit.flagsPreserveNormalized)).trans (normCells i.val i.isLt)
  refine ⟨result.val, castTrace.concat (sigmoidTrace.concat (sumTrace.concat
    (denomTrace.concat (normTrace.concat (flagTrace.concat filterTrace))))), ?_, ?_, ?_, ?_, ?_⟩
  · intro region off outside
    exact (filter_frame r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val region off
      (outside (d.clean, 512) (by simp [writes]))).trans
      ((isnan_frame r.flags rest 512 d.normalized d.flags norm.val region off
        (outside (d.flags, 512) (by simp [writes]))).trans
        ((normalization_frame r.div rest 512 d.sigmoid d.denominator d.normalized denom.val region off
          (outside (d.normalized, 512) (by simp [writes]))).trans
          ((denominator_frame r.denominator rest 32 d.summed d.denominator summed.val region off
            (outside (d.denominator, 32) (by simp [writes]))).trans
            ((rowSum_frame r.sum rest 32 d.sigmoid d.summed sigmoid.val region off
              (outside (d.summed, 32) (by simp [writes]))).trans
              ((sigmoid_frame r.sigmoid (arithmeticModel rest) 512 d.widened d.sigmoid widened.val region off
                (outside (d.sigmoid, 512) (by simp [writes]))).trans
                (cast_frame r.widen rest 512 d.widened s region off (outside (d.widened, 512) (by simp [writes]))))))))
  · intro i
    exact filter_finite r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val
      (Nat.le_refl _) i.val i.isLt _ (still i) (flagCells i.val i.isLt)
  · intro i
    exact (filter_frame r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val _ _
      (Or.inl fit.filterPreservesNormalized)).trans (still i)
  · intro off inside
    exact (filter_frame r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val _ _
      (Or.inl fit.filterPreservesSigmoid)).trans
      ((isnan_frame r.flags rest 512 d.normalized d.flags norm.val _ _ (Or.inl fit.flagsPreserveSigmoid)).trans
        ((normalization_frame r.div rest 512 d.sigmoid d.denominator d.normalized denom.val _ _
          (Or.inl fit.divPreservesSigmoid)).trans
          ((denominator_frame r.denominator rest 32 d.summed d.denominator summed.val _ _
            (Or.inl fit.denomPreservesSigmoid)).trans
            ((rowSum_frame r.sum rest 32 d.sigmoid d.summed sigmoid.val _ _
              (Or.inl fit.sumPreservesSigmoid)).trans (sigmoids off inside)))))
  · intro row inside
    exact (filter_frame r.filter rest 512 d.literalNaN d.normalized d.flags d.clean flags.val _ _
      (Or.inl fit.filterPreservesDenom)).trans
      ((isnan_frame r.flags rest 512 d.normalized d.flags norm.val _ _ (Or.inl fit.flagsPreserveDenom)).trans
        ((normalization_frame r.div rest 512 d.sigmoid d.denominator d.normalized denom.val _ _
          (Or.inl fit.divPreservesDenom)).trans (denomCells row inside)))

#axiomsClean prepare_scores

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.PrepareScores
