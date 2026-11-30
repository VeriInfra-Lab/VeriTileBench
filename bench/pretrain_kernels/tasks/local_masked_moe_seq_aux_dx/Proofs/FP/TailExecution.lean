import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CountStage
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside Window)

noncomputable section

structure Stage (rest : Algebra Word) where
  code : List ComputeStmt
  write : Window
  finish : State Word → State Word
  trace : ∀ s, Trace (model rest) bounds code s (finish s)
  frame : ∀ s, Frames [write] s (finish s)

def stage (rest : Algebra Word) (source shape : ComputeKernel)
    (same : source.surfaceBody = shape.surfaceBody) (output : RegionName) (size : Nat)
    (exec : (s : State Word) →
      {t : State Word // run (model rest) shape.surfaceBody s = some t})
    (safe : ∀ s, Safety.traceSafeList (model rest) bounds shape.surfaceBody s)
    (frame : ∀ s r off, r ≠ output ∨ size ≤ off → (exec s).val.mem r off = s.mem r off) :
    Stage rest where
  code := source.surfaceBody
  write := (output, size)
  finish := fun s => (exec s).val
  trace := fun s => by
    rw [same]
    exact ⟨(exec s).property, safe s⟩
  frame := fun s r off outside => frame s r off (outside (output, size) (by simp))

def code {rest : Algebra Word} : List (Stage rest) → List ComputeStmt
  | [] => []
  | step :: tail => step.code ++ code tail

def execute {rest : Algebra Word} : List (Stage rest) → State Word → State Word
  | [], s => s
  | step :: tail, s => execute tail (step.finish s)

theorem traced {rest : Algebra Word} (steps : List (Stage rest)) (s : State Word) :
    Trace (model rest) bounds (code steps) s (execute steps s) := by
  induction steps generalizing s with
  | nil =>
    constructor
    · simp [code, execute, run]
    · simp [code]
  | cons step tail ih => exact (step.trace s).concat (ih (step.finish s))

theorem framed {rest : Algebra Word} (steps : List (Stage rest)) (s : State Word) :
    Frames (steps.map Stage.write) s (execute steps s) := by
  induction steps generalizing s with
  | nil => intro r off _; rfl
  | cons step tail ih => exact (step.frame s).append (ih (step.finish s))

theorem preserve {rest : Algebra Word} (steps : List (Stage rest)) (s : State Word)
    (r : RegionName) (off : Nat) (absent : r ∉ (steps.map Stage.write).map Prod.fst) :
    (execute steps s).mem r off = s.mem r off := by
  apply framed steps s
  intro w known
  left
  intro same
  apply absent
  rw [same]
  exact List.mem_map.mpr ⟨w, known, rfl⟩

theorem counter (rest : Algebra Word) (names : CountStage.Names)
    (input : 64 ≤ bounds names.source) (output : 4 ≤ bounds names.destination) (s : State Word) :
    ∃ t, Trace (model rest) bounds (CountStage.code names) s t ∧
      (∀ row : Fin 4, t.mem names.destination row.val =
        Cell.mk .int (CountStage.total names s row.val 16)) ∧
      Frames [(names.destination, 4)] s t := by
  obtain ⟨t, ran, safe, counts, frame⟩ := CountStage.execute names (model rest) bounds input output s
  exact ⟨t, ⟨ran, safe⟩, counts,
    fun r off outside => frame r off (outside (names.destination, 4) (by simp))⟩

#axiomsClean traced
#axiomsClean framed
#axiomsClean preserve
#axiomsClean counter

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
