import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.MappedOffset
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.WeightProjectionInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm.AddressPlan (Offset)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def leftBase (rows : Nat) : Op .nat [rows, 256] :=
  .add .nat (.consL (.consR .nil))
    (.mul .nat .scalarR (.expandDim (shape := [256]) ⟨0, by decide⟩ (.ref .nat [256] "r73_lane")) (.constNat 3584))
    (.expandDim (shape := [rows]) (⟨1, by decide⟩ : Fin 2) (.ref .nat [rows] "r73_row"))

def rightBase (cols : Nat) : Op .nat [256, cols] :=
  .add .nat (.consR (.consL .nil))
    (.mul .nat .scalarR (.expandDim (shape := [256]) ⟨1, by decide⟩ (.ref .nat [256] "r73_lane")) (.constNat 256))
    (.expandDim (shape := [cols]) (⟨0, by decide⟩ : Fin 2) (.ref .nat [cols] "r73_col"))

def leftOffset : Offset :=
  let page := Offset.times (.remainder (.quotient .lane 458752) 2) 458752
  let row := Offset.remainder (.quotient .lane 3584) 128
  let flat := Offset.plus (.plus page (.times row 3584)) (.remainder .lane 3584)
  .plus (.plus (.plus page (.times (.remainder (.quotient flat 448) 8) 57344))
    (.times row 448)) (.remainder flat 448)

def rightOffset : Offset :=
  .plus (.plus (.times (.remainder (.quotient .lane 32768) 2) 32768)
    (.times (.remainder (.quotient .lane 256) 128) 256)) (.remainder .lane 256)

def leftCoordinates {rows : Nat} (i : TileIndex [rows, 256]) :=
  i.2.1.val * 3584 + i.1.val

def rightCoordinates {cols : Nat} (i : TileIndex [256, cols]) :=
  i.1.val * 256 + i.2.1.val

private abbrev leftRegion : Region .bf16 := ⟨"vcat_5"⟩
private abbrev rightRegion : Region .bf16 := ⟨"vto_copy_22"⟩

def leftCode (rows : Nat) : ComputeStmt :=
  .assign .bf16 [rows, 256] "r73_left" (.alg (local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load leftRegion (leftBase rows) leftOffset))

def rightCode (cols : Nat) : ComputeStmt :=
  .assign .bf16 [256, cols] "r73_right" (.alg (local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load rightRegion (rightBase cols) rightOffset))

def leftWords (rows : Nat) (s : State Word) : Values Word .bf16 [rows, 256] :=
  fun i => (s.mem "vcat_5" (leftOffset.evaluate (leftCoordinates i))).read .bf16

def rightWords (cols : Nat) (s : State Word) : Values Word .bf16 [256, cols] :=
  fun i => (s.mem "vto_copy_22" (rightOffset.evaluate (rightCoordinates i))).read .bf16

private theorem left_base (M : Algebra Word) (rows : Nat) (s : State Word)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val)) :
    FP.Structural.evalOp M none (leftBase rows) s = some leftCoordinates := by
  simp [leftBase, leftCoordinates, evalOp_unfold, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, TileShape.axisDim, Option.bind, row, lane] <;> (funext i; rfl)

private theorem right_base (M : Algebra Word) (cols : Nat) (s : State Word)
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val)) :
    FP.Structural.evalOp M none (rightBase cols) s = some rightCoordinates := by
  simp [rightBase, rightCoordinates, evalOp_unfold, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, TileShape.axisDim, Option.bind, col, lane] <;> (funext i; rfl)

theorem left_read (M : Algebra Word) (rows : Nat) (s : State Word)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val)) :
    step M (leftCode rows) s = some (s.setReg "r73_left" .bf16 [rows, 256] (leftWords rows s)) := by
  have words := local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load_eval M none s leftRegion (leftBase rows) leftCoordinates
    (left_base M rows s row lane) leftOffset
  simp only [leftCode, step, evalExpr, words, Option.bind_some]
  try rfl

theorem right_read (M : Algebra Word) (cols : Nat) (s : State Word)
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val)) :
    step M (rightCode cols) s = some (s.setReg "r73_right" .bf16 [256, cols] (rightWords cols s)) := by
  have words := local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load_eval M none s rightRegion (rightBase cols) rightCoordinates
    (right_base M cols s col lane) rightOffset
  simp only [rightCode, step, evalExpr, words, Option.bind_some]
  try rfl

private theorem left_range (page headBlock row c : Nat) :
    page % 2 * 458752 + headBlock % 8 * 57344 + row % 128 * 448 + c % 448 < 917504 := by
  have p := Nat.mod_lt page (by decide : 0 < 2)
  have h := Nat.mod_lt headBlock (by decide : 0 < 8)
  have r := Nat.mod_lt row (by decide : 0 < 128)
  have col := Nat.mod_lt c (by decide : 0 < 448)
  omega

private theorem right_range (page row c : Nat) :
    page % 2 * 32768 + row % 128 * 256 + c % 256 < 65536 := by
  have p := Nat.mod_lt page (by decide : 0 < 2)
  have r := Nat.mod_lt row (by decide : 0 < 128)
  have col := Nat.mod_lt c (by decide : 0 < 256)
  omega

private theorem left_offset_fit (i : Nat) : leftOffset.evaluate i < 917504 := by
  let flat := (i / 458752 % 2 * 458752 + i / 3584 % 128 * 3584) + i % 3584
  exact left_range (i / 458752) (flat / 448) (i / 3584) flat

private theorem right_offset_fit (i : Nat) : rightOffset.evaluate i < 65536 :=
  right_range (i / 32768) (i / 256) i

theorem left_safe (M : Algebra Word) (bounds : RegionName → Nat) (rows : Nat) (s : State Word)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val))
    (fit : 917504 ≤ bounds "vcat_5") :
    Safety.stepSafe M bounds (leftCode rows) s := by
  have baseSafe : Safety.safeOp M none bounds s (leftBase rows) := by
    simp [leftBase, Safety.safeOp.eq_def]
  have reads := local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load_safe M none s bounds leftRegion (leftBase rows) leftCoordinates
    (left_base M rows s row lane) baseSafe leftOffset (fun i => (left_offset_fit _).trans_le fit)
  simpa only [leftCode, Safety.stepSafe, Safety.safeExpr] using reads

theorem right_safe (M : Algebra Word) (bounds : RegionName → Nat) (cols : Nat) (s : State Word)
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (lane : s.regs .nat [256] "r73_lane" = some (fun i => i.1.val))
    (fit : 65536 ≤ bounds "vto_copy_22") :
    Safety.stepSafe M bounds (rightCode cols) s := by
  have baseSafe : Safety.safeOp M none bounds s (rightBase cols) := by
    simp [rightBase, Safety.safeOp.eq_def]
  have reads := local_mla_fa4_hd256_absorb_sink_wgrad.MappedOffset.load_safe M none s bounds rightRegion (rightBase cols) rightCoordinates
    (right_base M cols s col lane) baseSafe rightOffset (fun i => (right_offset_fit _).trans_le fit)
  simpa only [rightCode, Safety.stepSafe, Safety.safeExpr] using reads

#axiomsClean left_read
#axiomsClean right_read
#axiomsClean left_safe
#axiomsClean right_safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.WeightProjectionInput
