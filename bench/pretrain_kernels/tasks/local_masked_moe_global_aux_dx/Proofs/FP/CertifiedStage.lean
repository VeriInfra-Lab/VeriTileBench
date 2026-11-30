import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CountSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CertifiedStage

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside Window)
open VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx
open CounterexampleInputs (bounds model)

noncomputable section

structure Stage (rest : Algebra Word) where
  code : List ComputeStmt
  output : Window
  finish : State Word → State Word
  traced : ∀ s, Trace (model rest) bounds code s (finish s)
  frames : ∀ s, Frames [output] s (finish s)

def dense (rest : Algebra Word) (code : List ComputeStmt) (out : RegionName) (size : Nat)
    (eval : (s : State Word) → {t : State Word // run (model rest) code s = some t})
    (safe : ∀ s, Safety.traceSafeList (model rest) bounds code s)
    (keep : ∀ s r off, r ≠ out ∨ size ≤ off → (eval s).val.mem r off = s.mem r off) : Stage rest where
  code := code
  output := (out, size)
  finish := fun s => (eval s).val
  traced := fun s => ⟨(eval s).property, safe s⟩
  frames := fun s r off outside => keep s r off (outside (out, size) (by simp))

def code {rest : Algebra Word} (stages : List (Stage rest)) : List ComputeStmt :=
  (stages.map Stage.code).flatten

def execute {rest : Algebra Word} : List (Stage rest) → State Word → State Word
  | [], s => s
  | h :: t, s => execute t (h.finish s)

theorem traced {rest : Algebra Word} (stages : List (Stage rest)) (s : State Word) :
    Trace (model rest) bounds (code stages) s (execute stages s) := by
  induction stages generalizing s with
  | nil =>
      constructor
      · simp [code, execute, run]
      · exact Safety.traceSafeList_nil _ _ _
  | cons first remaining ih => exact (first.traced s).concat (ih (first.finish s))

theorem framed {rest : Algebra Word} (stages : List (Stage rest)) (s : State Word) :
    Frames (stages.map Stage.output) s (execute stages s) := by
  induction stages generalizing s with
  | nil => intro r off _; rfl
  | cons first remaining ih => exact (first.frames s).append (ih (first.finish s))

theorem preserves {rest : Algebra Word} (stages : List (Stage rest)) (s : State Word)
    (r : RegionName) (off : Nat) (notWritten : r ∉ (stages.map Stage.output).map Prod.fst) :
    (execute stages s).mem r off = s.mem r off := by
  apply framed stages s
  intro w member
  left
  intro e
  apply notWritten
  rw [e]
  exact List.mem_map.mpr ⟨w, member, rfl⟩

theorem kept_cell {rest : Algebra Word} (step : Stage rest) (before after : State Word)
    (link : after = step.finish before) (region : RegionName) (off : Nat)
    (other : region ≠ step.output.1) : after.mem region off = before.mem region off := by
  rw [link]
  apply step.frames before region off
  intro w known
  simp only [List.mem_singleton] at known
  subst w
  exact Or.inl other

theorem observed_cell {rest : Algebra Word} (step : Stage rest) (before after : State Word)
    (link : after = step.finish before) (region : RegionName) (off : Nat) (value : Cell Word)
    (word : (step.finish before).mem region off = value) : after.mem region off = value :=
  (congrArg (fun state : State Word => state.mem region off) link).trans word

def scalarAction (rest : Algebra Word) (op : Normalizer.Operation) (d : Normalizer.Names)
    (source : 1 ≤ bounds d.source) (destination : 1 ≤ bounds d.destination) : Stage rest :=
  dense rest (Normalizer.code op d) d.destination 1
    (Normalizer.execute op d (model rest))
    (Normalizer.safe op d (model rest) bounds source destination)
    (Normalizer.frame op d (model rest))

theorem scalar_read (rest : Algebra Word) (op : Normalizer.Operation) (d : Normalizer.Names)
    (source : 1 ≤ bounds d.source) (destination : 1 ≤ bounds d.destination)
    (s : State Word) (value : Int) (read : s.mem d.source 0 = Cell.mk .int value) :
    ((scalarAction rest op d source destination).finish s).mem d.destination 0 =
      Cell.mk .int (Normalizer.word op value) := by
  change (Normalizer.execute op d (model rest) s).val.mem d.destination 0 = _
  rw [Normalizer.readback, read, Cell.read_same]

private theorem total_exists (rest : Algebra Word) (d : TokenCount.Names)
    (source : 16 ≤ bounds d.source) (destination : 1 ≤ bounds d.destination)
    (s : State Word) :
    ∃ t, Trace (model rest) bounds (TokenCount.code d) s t ∧ Frames [(d.destination, 1)] s t ∧
      t.mem d.destination 0 = Cell.mk .int (TokenCount.total d s 16) := by
  obtain ⟨t, ran, safe, result, frame⟩ :=
    TokenCount.execute d (model rest) bounds source destination s
  refine ⟨t, ⟨ran, safe⟩, ?_, result 0⟩
  intro q off outside
  exact frame q off (outside (d.destination, 1) (by simp))

def totalAction (rest : Algebra Word) (d : TokenCount.Names)
    (source : 16 ≤ bounds d.source) (destination : 1 ≤ bounds d.destination) : Stage rest where
  code := TokenCount.code d
  output := (d.destination, 1)
  finish := fun s => Classical.choose (total_exists rest d source destination s)
  traced := fun s => (Classical.choose_spec (total_exists rest d source destination s)).1
  frames := fun s => (Classical.choose_spec (total_exists rest d source destination s)).2.1

theorem total_read (rest : Algebra Word) (d : TokenCount.Names)
    (source : 16 ≤ bounds d.source) (destination : 1 ≤ bounds d.destination)
    (s : State Word) (cells : Nat → Int)
    (read : ∀ i < 16, s.mem d.source i = Cell.mk .int (cells i)) :
    ((totalAction rest d source destination).finish s).mem d.destination 0 =
      Cell.mk .int (CountSources.sumPrefix cells 16) := by
  change (Classical.choose (total_exists rest d source destination s)).mem d.destination 0 = _
  rw [(Classical.choose_spec (total_exists rest d source destination s)).2.2,
    CountSources.total_of_cells d s cells (fun i h => by rw [read i h, Cell.read_same]) 16 (by decide)]

#axiomsClean traced
#axiomsClean framed
#axiomsClean preserves
#axiomsClean kept_cell
#axiomsClean observed_cell
#axiomsClean scalar_read
#axiomsClean total_read

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CertifiedStage
