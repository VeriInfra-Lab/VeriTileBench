import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Result
import VeriTile.Triton.Float.GuardedProgramIO
import Mathlib.Tactic.FinCases

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16 one16)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def io (seq : Nat) (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[16*seq*128],"q"⟩,⟨.bf16,[8*seq*128],"k"⟩,⟨.bf16,[8*seq*128],"v"⟩]
  outputs := [⟨.bf16,[seq*16*128],"out"⟩]
  scratch := []
  buffers := ["q","k","v","out"]
  read := fun _ _ j => TileShape.linearIndex _ j
  inputMask := fun _ _ _ => True
  write := fun _ _ j => TileShape.linearIndex _ j
  outputMask := fun _ _ _ => True
  scratchWrite := fun _ _ j => TileShape.linearIndex _ j
  scratchMask := fun _ _ _ => True
  schedule := fun _ => []
  encode := id
  observe := fun _ _ => id

def admissible {α : Type} (seq : Nat) (_vals : (io seq α).Inputs) : Prop := True

def witnessVals (seq : Nat) : (io seq Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j => value16 (qWord (j.1.val%128))
  · exact fun j => value16 (kWord (j.1.val%128))
  · exact fun j => value16 (vWord seq j.1.val)

def bounds (seq : Nat) (q : RegionName) :=
  if q="q" then 16*seq*128
  else if q="k" then 8*seq*128
  else if q="v" then 8*seq*128
  else if q="out" then seq*16*128 else 0

theorem bounds_q (seq : Nat) : bounds seq "q"=16*seq*128 := by simp [bounds]
theorem bounds_k (seq : Nat) : bounds seq "k"=8*seq*128 := by simp [bounds]
theorem bounds_v (seq : Nat) : bounds seq "v"=8*seq*128 := by simp [bounds]
theorem bounds_out (seq : Nat) : bounds seq "out"=seq*16*128 := by simp [bounds]

theorem witness_in_bounds (seq : Nat) : (io seq Carrier).InBounds (bounds seq) (witnessVals seq) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    have none : q≠"q" ∧ q≠"k" ∧ q≠"v" ∧ q≠"out" := by
      simpa [io] using outside
    simp only [bounds,if_neg none.1,if_neg none.2.1,if_neg none.2.2.1,if_neg none.2.2.2]
  · intro i j _
    fin_cases i
    · change TileShape.linearIndex [16*seq*128] j < bounds seq "q"
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bounds_q] using j.1.isLt
    · change TileShape.linearIndex [8*seq*128] j < bounds seq "k"
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bounds_k] using j.1.isLt
    · change TileShape.linearIndex [8*seq*128] j < bounds seq "v"
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bounds_v] using j.1.isLt
  · intro o j _
    fin_cases o
    change TileShape.linearIndex [seq*16*128] j < bounds seq "out"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bounds_out] using j.1.isLt
  · intro s
    fin_cases s

theorem witness_input_cells (seq : Nat) :
    (io seq Carrier).InputCells (witnessVals seq) (witnessState seq) := by
  intro i j _
  fin_cases i
  · change (witnessState seq).mem "q" (TileShape.linearIndex [16*seq*128] j) =
      Cell.mk .bf16 (value16 (qWord (j.1.val%128)))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState seq).mem "k" (TileShape.linearIndex [8*seq*128] j) =
      Cell.mk .bf16 (value16 (kWord (j.1.val%128)))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState seq).mem "v" (TileShape.linearIndex [8*seq*128] j) =
      Cell.mk .bf16 (value16 (vWord seq j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    ScheduleSafe (bounds (n+2)) [{kernel:=fixedSource n candidate,backend:=model rest,pids:=fun _=>0}]
      (witnessState (n+2)) := by
  rw [scheduleSafe_singleton]
  exact Generic.source_safe (model rest) (dotOracle rest) (dot_support rest) candidate (n+2) (by omega)
    (bounds (n+2)) (by simp [bounds_q]) (by simp [bounds_k]) (by simp [bounds_v]) (by simp [bounds_out])
    (witnessState (n+2))

theorem output_distinct :
    Cell.mk .bf16 (value16 (outWord16 Bool.false))≠Cell.mk .bf16 (value16 (outWord16 Bool.true)) := by
  intro eq
  have words := congrArg (fun c : Cell Carrier => (Cell.read .bf16 c).1.bits.toNat) eq
  change 0x3f80=0x0000 at words
  omega

#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_safe
#axiomsClean output_distinct
end
end VeriTile.Triton.FP.FiniteMaskAttention
