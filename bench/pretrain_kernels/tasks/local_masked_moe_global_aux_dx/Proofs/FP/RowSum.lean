import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRegisters
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward
open VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution (reg reg_eq_iff)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def rowSumSource (stem : String) (rows : Nat) (input output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [rows] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange rows)),
    ComputeStmt.assign TileDType.nat [16] (reg stem .lane) (ComputeExpr.alg (Op.arange 16)),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.reduceSum ⟨1, (by exact (by decide : 1 < 2))⟩ «false»
            (Op.load TileDType.real
              (MemAccess.region (Region.cast input)
                (Op.add NumericDType.nat Broadcast.nil.consL.consR
                  (Op.mul NumericDType.nat Broadcast.scalarR
                    (Op.expandDim ⟨1, (by exact (by decide : 1 < 2))⟩
                      (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
                    (Op.constNat 16))
                  (Op.expandDim ⟨0, (by exact (by decide : 0 < 2))⟩
                    (Op.ref TileDType.nat [16] (reg stem .lane)))))
              MaskOpt.none)))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [rows] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))),
    ComputeStmt.store TileDType.real [rows] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))) MaskOpt.none]

def rowSumRun (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (rowSumSource stem rows input output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [rowSumSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    VeriTile.Triton.FP.PermuteProbabilityPair.model, VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem rowSum_safe (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows * 16 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (rowSumSource stem rows input output) s := by
  simp [rowSumSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    VeriTile.Triton.FP.PermuteProbabilityPair.model, VeriTile.Triton.FP.PermutePair.profile]
  constructor
  · intro row lane
    apply Nat.lt_of_lt_of_le _ inputBound
    have rowBound := row.isLt
    have laneBound := lane.isLt
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem rowSum_frame (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (rowSumRun stem rest rows input output s).val.mem r off = s.mem r off := by
  simp only [rowSumRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows output _ _ r off outside

def orderedRowSum (row : Nat) (values : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  (List.finRange 16).foldl (fun acc lane => FP.add .ieeeValue acc (values (row * 16 + lane.val)))
    (FP.Value.zero .fp32)

theorem rowSum_values (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (read : ∀ off < rows * 16, s.mem input off = Cell.mk .real (store32 (values off)))
    (row : Nat) (inside : row < rows) :
    (rowSumRun stem rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedRowSum row values)) := by
  let loaded := fun lane : Fin 16 =>
    ((s.mem input (row * 16 + lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 16 => values (row * 16 + lane.val) := by
    funext lane
    have valid : row * 16 + lane.val < rows * 16 := by
      have := lane.isLt
      omega
    dsimp only [loaded]
    rw [read _ valid]
    rfl
  let publish := fun items : Fin 16 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 16).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [rowSumRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows output _ _ row inside]
  exact equal

theorem rowSum_at (stem : String) (rest : Algebra Word) (rows : Nat)
    (input output : RegionName) (s : State Word) (row : Fin rows) (values : Fin 16 → FP.Value .fp32)
    (read : ∀ lane : Fin 16, s.mem input (row.val * 16 + lane.val) = Cell.mk .real (store32 (values lane))) :
    (rowSumRun stem rest rows input output s).val.mem output row.val =
      Cell.mk .real (store32 ((List.finRange 16).foldl
        (fun acc lane => FP.add .ieeeValue acc (values lane)) (FP.Value.zero .fp32))) := by
  let loaded := fun lane : Fin 16 => ((s.mem input (row.val * 16 + lane.val)).read .real).f32
  have same : loaded = values := by
    funext lane
    dsimp only [loaded]
    rw [read lane, Cell.read_same]
    rfl
  let publish := fun words : Fin 16 → FP.Value .fp32 => Cell.mk .real
    (store32 ((List.finRange 16).foldl (fun acc lane => FP.add .ieeeValue acc (words lane)) (FP.Value.zero .fp32)))
  have result := congrArg publish same
  simp only [rowSumRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows output _ _ _ row.isLt]
  exact result

#axiomsClean rowSum_at
#axiomsClean rowSumRun
#axiomsClean rowSum_safe
#axiomsClean rowSum_frame
#axiomsClean rowSum_values

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
