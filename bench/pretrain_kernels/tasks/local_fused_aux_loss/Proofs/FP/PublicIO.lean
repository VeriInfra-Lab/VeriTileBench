import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.OriginalNumerics
import Mathlib.Tactic.FinCases

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

def io (rows cols : Nat) (α : Type) : ProgramIO α α where
  inputs := [⟨.real, [rows*cols], "input0"⟩, ⟨.real, [cols], "input1"⟩, ⟨.nat, [1], "configurationSmCount"⟩]
  outputs := [⟨.real, [1], "out"⟩]
  scratch := [⟨.real, [cols], "vsum_1"⟩, ⟨.real, [cols], "vmul"⟩, ⟨.real, [1], "vsum_2"⟩,
    ⟨.real, [1], "vmul_1"⟩, ⟨.real, [rows], "candidate_vaux_forward_partials"⟩,
    ⟨.real, [1], "candidate_vaux_forward"⟩]
  buffers := ["input0", "input1", "configurationSmCount", "out", "vsum_1", "vmul", "vsum_2",
    "vmul_1", "candidate_vaux_forward_partials", "candidate_vaux_forward"]
  read := fun _ _ => TileShape.linearIndex _
  inputMask := fun _ _ _ => True
  write := fun _ _ => TileShape.linearIndex _
  outputMask := fun _ _ _ => True
  scratchWrite := fun _ _ => TileShape.linearIndex _
  scratchMask := fun _ _ _ => True
  schedule := fun _ => []
  encode := id
  observe := fun _ _ => id

def admissible {α : Type} {rows cols : Nat} (vals : (io rows cols α).Inputs) : Prop :=
  Nat.lt 0 (vals (2 : Fin 3) ((0 : Fin 1), PUnit.unit))

def witnessVals (rows cols : Nat) : (io rows cols Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · exact fun j => first (j.1.val / cols) (j.1.val % cols)
  · exact fun j => weight j.1.val
  · exact fun _ => (1 : Nat)

theorem admissible_witness (rows cols : Nat) : admissible (witnessVals rows cols) := by
  change 0 < 1
  decide

def witnessState (cols : Nat) : State Carrier where
  mem := fun r off =>
    if r = "input0" then Cell.mk .real (first (off / cols) (off % cols))
    else if r = "input1" then Cell.mk .real (weight off)
    else if r = "configurationSmCount" then Cell.mk .nat 1
    else Cell.mk .real zero
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def windowBound (rows cols : Nat) : Nat := max (rows*cols) (max rows (max cols 1))
def witnessBounds (rows cols : Nat) (r : RegionName) : Nat :=
  if r ∈ (io rows cols Carrier).buffers then windowBound rows cols else 0

theorem bounds_sufficient (rows cols : Nat) : Bounds rows cols (witnessBounds rows cols) := by
  constructor <;> simp [witnessBounds, io, windowBound]

theorem witness_input_cells (rows cols : Nat) :
    (io rows cols Carrier).InputCells (witnessVals rows cols) (witnessState cols) := by
  intro i j active
  fin_cases i
  · change (witnessState cols).mem "input0" (TileShape.linearIndex [rows*cols] j) =
      Cell.mk .real (first (j.1.val / cols) (j.1.val % cols))
    simp [witnessState, TileShape.linearIndex, TileShape.product]
  · change (witnessState cols).mem "input1" (TileShape.linearIndex [cols] j) =
      Cell.mk .real (weight j.1.val)
    simp [witnessState, TileShape.linearIndex, TileShape.product]
  · change (witnessState cols).mem "configurationSmCount" (TileShape.linearIndex [1] j) = Cell.mk .nat 1
    simp [witnessState]

theorem witness_data (rows cols : Nat) : WitnessInputs rows cols (witnessState cols) := by
  constructor
  · intro i j
    have positive : 0 < cols := Nat.zero_lt_of_lt j.isLt
    have row : (i.val*cols+j.val)/cols = i.val := by
      rw [Nat.mul_comm i.val cols, Nat.add_comm, Nat.add_mul_div_left _ _ positive,
        Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have col : (i.val*cols+j.val)%cols = j.val := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt j.isLt]
    simp [witnessState, row, col]
  · intro j
    simp [witnessState]
  · simp [witnessState]

theorem witness_in_bounds (rows cols : Nat) :
    (io rows cols Carrier).InBounds (witnessBounds rows cols) (witnessVals rows cols) := by
  have b := bounds_sufficient rows cols
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r outside
    simp only [witnessBounds, if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [rows*cols] at j
      change TileShape.linearIndex [rows*cols] j < witnessBounds rows cols "input0"
      exact Nat.lt_of_lt_of_le (by simpa [TileShape.linearIndex, TileShape.product] using j.1.isLt) b.input0
    · change TileIndex [cols] at j
      change TileShape.linearIndex [cols] j < witnessBounds rows cols "input1"
      exact Nat.lt_of_lt_of_le (by simpa [TileShape.linearIndex, TileShape.product] using j.1.isLt) b.input1
    · change TileIndex [1] at j
      change TileShape.linearIndex [1] j < witnessBounds rows cols "configurationSmCount"
      exact Nat.lt_of_lt_of_le (by simpa [TileShape.linearIndex, TileShape.product] using j.1.isLt) b.configuration
  · intro o j active
    fin_cases o
    change TileIndex [1] at j
    change TileShape.linearIndex [1] j < witnessBounds rows cols "out"
    exact Nat.lt_of_lt_of_le (by simpa [TileShape.linearIndex, TileShape.product] using j.1.isLt) b.out
  · intro k j active
    fin_cases k
    all_goals
      change j.1.val * 1 + 0 < _
      simp only [Nat.mul_one, Nat.add_zero]
      apply Nat.lt_of_lt_of_le j.1.isLt
      first | exact b.sum1 | exact b.mul | exact b.sum2 | exact b.scale | exact b.partials | exact b.forward

#axiomsClean admissible_witness
#axiomsClean bounds_sufficient
#axiomsClean witness_input_cells
#axiomsClean witness_data
#axiomsClean witness_in_bounds
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
