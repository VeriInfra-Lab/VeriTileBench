import bench.bug_detection.tasks.rope_theta_mismatch.Proofs.FP.AngleExecution
import bench.bug_detection.tasks.rope__sq16.Proofs.FP.Output

namespace VeriTile.Triton.FP.RotaryAngle
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier offset inputAt)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def theta (v : Variant) : ℝ :=
  match v with
  | .newTheta => 1000000.0
  | _ => 10000.0

def scaledExponent (M : Algebra Carrier) (j : Nat) : Carrier :=
  M.binary (some .fp64) .real .div
    (M.binary (some .fp64) .real .mul
      (M.literal (some .fp64) .real (-2.0))
      (M.cast (some .fp64) .real .real (M.fromNat (some .fp32) (j%64))))
    (M.literal (some .fp64) .real 128.0)

def frequency (M : Algebra Carrier) (v : Variant) (j : Nat) : Carrier :=
  let p := some ComputeDType.fp64
  let exponent := scaledExponent M j
  let q := some ComputeDType.fp32
  let raw := M.cast q .real .real (M.binary p .real .pow (M.literal p .real (theta v)) exponent)
  match v with
  | .narrowFrequency => M.cast q .bf16 .real (M.cast q .real .bf16 raw)
  | _ => raw

def phase (M : Algebra Carrier) (v : Variant) (sequence r j : Nat) : Carrier :=
  let p := some ComputeDType.fp32
  let position := M.cast p .real .real (M.fromNat p (r%sequence))
  let angle := M.binary p .real .mul position (frequency M v j)
  match v with
  | .halfAngle => M.cast p .fp16 .real (M.cast p .real .fp16 angle)
  | _ => M.cast p .real .real (M.cast p .real .real angle)

def scalarResult (M : Algebra Carrier) (v : Variant) (sequence : Nat) (s : State Carrier)
    (r j : Nat) : Carrier :=
  let p := some ComputeDType.fp32
  let angle := phase M v sequence r j
  let cosine := M.cast none .real .bf16 (M.unary p .cos angle)
  let sine := M.cast none .real .bf16 (M.unary p .sin angle)
  let x := M.cast none .bf16 .bf16 (inputAt s r j)
  let z := M.cast none .bf16 .bf16 (inputAt s r (if j<64 then j+64 else j-64))
  let z := if j<64 then M.unary none (.neg .bf16) z else z
  M.cast none .bf16 .bf16 (M.binary none .bf16 .add
    (M.binary none .bf16 .mul x cosine) (M.binary none .bf16 .mul z sine))

theorem execution_mem (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier) :
    (execution M v rows sequence s).val.mem =
      ((TileShape.allIndices [rows,128]).foldl
        (fun t i => t.write "out" (offset i) (Cell.mk .bf16
          (scalarResult M v sequence s i.1.val i.2.1.val))) s).mem := by
  have fullWidth (j : Fin 128) : j.val < 128 := j.isLt
  cases v <;> simp only [execution]
  all_goals rw [FP.SiluExpansion.scatter_memory, FP.SiluExpansion.scatter_memory]
  all_goals
    simp only [offset, scalarResult, phase, theta, frequency, scaledExponent, inputAt, bop, ofFloat, toFloat, integralMod,
      integralFloorDiv, Broadcast.leftIndex, Broadcast.rightIndex, Function.comp_apply,
      Nat.add_zero, Bool.false_eq_true, decide_eq_true_eq, fullWidth, if_true, ↓reduceIte, id_eq]

theorem output_cell (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier)
    (i : TileIndex [rows,128]) :
    (execution M v rows sequence s).val.mem "out" (offset i) =
      Cell.mk .bf16 (scalarResult M v sequence s i.1.val i.2.1.val) := by
  rw [execution_mem]
  apply State.scatter_readback
  have equal : @offset rows = TileShape.linearIndex [rows,128] := by
    funext j
    simp [offset, TileShape.linearIndex, TileShape.product]
  rw [equal]
  exact FP.DenseTile.linearIndex_injective [rows,128]

theorem output_at (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier)
    (row : Fin rows) (j : Fin 128) :
    (execution M v rows sequence s).val.mem "out" (row.val*128+j.val) =
      Cell.mk .bf16 (scalarResult M v sequence s row.val j.val) :=
  output_cell M v rows sequence s (row,j,PUnit.unit)

theorem output_value (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier)
    (row : Fin rows) (j : Fin 128) (off : Nat) (word : FP.Value .bf16)
    (address : row.val*128+j.val=off)
    (result : scalarResult M v sequence s row.val j.val = Carrier.bf word) :
    (execution M v rows sequence s).val.mem "out" off = Cell.mk .bf16 (.bf word) := by
  rw [← address, output_at, result]

theorem execution_witness (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier)
    (row : Fin rows) (j : Fin 128) (off : Nat) (word : FP.Value .bf16)
    (address : row.val*128+j.val=off)
    (result : scalarResult M v sequence s row.val j.val = Carrier.bf word) :
    ∃ t, run M (source v rows sequence).surfaceBody s=some t ∧
      t.mem "out" off = Cell.mk .bf16 (.bf word) :=
  ⟨(execution M v rows sequence s).val,(execution M v rows sequence s).property,
    output_value M v rows sequence s row j off word address result⟩

#axiomsClean execution_witness
#axiomsClean output_value
#axiomsClean output_at
#axiomsClean execution_mem
#axiomsClean output_cell
end
end VeriTile.Triton.FP.RotaryAngle
