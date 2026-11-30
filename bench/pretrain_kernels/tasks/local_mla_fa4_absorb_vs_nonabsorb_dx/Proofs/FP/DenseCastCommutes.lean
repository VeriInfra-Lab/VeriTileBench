import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.DenseCastCommutes

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.DenseRoundtrip (dense_frame)

noncomputable section

/-- A dense BF16 write with an address register and a value register. The value
for each lane reads a single buffer. -/
structure DenseCast (rows : Nat) where
  source : RegionName
  destination : RegionName
  index : RegName
  value : RegName
  cells : (Nat → Cell Word) → Nat → Value Word .bf16

def data {rows : Nat} (cast : DenseCast rows) (s : State Word) : Values Word .bf16 [rows] :=
  fun i => cast.cells (s.mem cast.source) i.1.val

def execute {rows : Nat} (cast : DenseCast rows) (s : State Word) : State Word :=
  let ready := (s.setReg cast.index .nat [rows] (fun i => i.1.val)).setReg cast.value .bf16 [rows] (data cast s)
  (TileShape.allIndices [rows]).foldl
    (fun acc i => acc.write cast.destination i.1.val (.mk .bf16 (data cast s i))) ready

theorem preserves_region {rows : Nat} (cast : DenseCast rows) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ cast.destination ∨ rows ≤ i) :
    (execute cast s).mem r i = s.mem r i := by
  unfold execute
  exact dense_frame rows cast.destination _ _ r i outside

theorem readback {rows : Nat} (cast : DenseCast rows) (s : State Word) (i : Nat) (inside : i < rows) :
    (execute cast s).mem cast.destination i = .mk .bf16 (cast.cells (s.mem cast.source) i) := by
  unfold execute
  exact dense_at rows cast.destination _ _ i inside

private theorem same_data {n m : Nat} (a : DenseCast n) (b : DenseCast m) (s : State Word)
    (outside : a.source ≠ b.destination) :
    data a (execute b s) = data a s := by
  have source : (execute b s).mem a.source = s.mem a.source := by
    funext i
    exact preserves_region b s a.source i (Or.inl outside)
  unfold data
  rw [source]

private theorem regs {rows : Nat} (cast : DenseCast rows) (s : State Word) :
    (execute cast s).regs =
      ((s.setReg cast.index .nat [rows] (fun i => i.1.val)).setReg cast.value .bf16 [rows] (data cast s)).regs := by
  unfold execute
  rw [State.scatter_regs]

private theorem scatter_context {ι : Type} (r : RegionName) (address : ι → Nat)
    (cell : ι → Cell Word) (indices : List ι) (s : State Word) :
    (indices.foldl (fun t i => t.write r (address i) (cell i)) s).numPids = s.numPids ∧
      (indices.foldl (fun t i => t.write r (address i) (cell i)) s).undef = s.undef := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i tail later =>
    simpa only [List.foldl_cons, State.write] using later (s.write r (address i) (cell i))

private theorem context {rows : Nat} (cast : DenseCast rows) (s : State Word) :
    (execute cast s).numPids = s.numPids ∧ (execute cast s).undef = s.undef := by
  unfold execute
  exact scatter_context _ _ _ _ _

private theorem state_eq (s t : State Word) (mem : s.mem = t.mem) (registers : s.regs = t.regs)
    (pids : s.pids = t.pids) (numPids : s.numPids = t.numPids) (undef : s.undef = t.undef) : s = t := by
  cases s
  cases t
  congr

theorem commute {n m : Nat} (a : DenseCast n) (b : DenseCast m) (s : State Word)
    (stores : a.destination ≠ b.destination)
    (aReads : a.source ≠ b.destination) (bReads : b.source ≠ a.destination)
    (indexIndex : a.index ≠ b.index) (indexValue : a.index ≠ b.value)
    (valueIndex : a.value ≠ b.index) (valueValue : a.value ≠ b.value) :
    execute a (execute b s) = execute b (execute a s) := by
  have aSource : (execute b s).mem a.source = s.mem a.source :=
    funext (fun i => preserves_region b s a.source i (Or.inl aReads))
  have bSource : (execute a s).mem b.source = s.mem b.source :=
    funext (fun i => preserves_region a s b.source i (Or.inl bReads))
  apply state_eq
  · funext r i
    by_cases isA : r = a.destination
    · subst r
      rw [preserves_region b (execute a s) a.destination i (Or.inl stores)]
      by_cases inside : i < n
      · rw [readback a _ i inside, readback a _ i inside, aSource]
      · rw [preserves_region a (execute b s) a.destination i (Or.inr (Nat.le_of_not_gt inside)),
          preserves_region b s a.destination i (Or.inl stores),
          preserves_region a s a.destination i (Or.inr (Nat.le_of_not_gt inside))]
    · by_cases isB : r = b.destination
      · subst r
        rw [preserves_region a (execute b s) b.destination i (Or.inl isA)]
        by_cases inside : i < m
        · rw [readback b _ i inside, readback b _ i inside, bSource]
        · rw [preserves_region b s b.destination i (Or.inr (Nat.le_of_not_gt inside)),
            preserves_region b (execute a s) b.destination i (Or.inr (Nat.le_of_not_gt inside)),
            preserves_region a s b.destination i (Or.inl isA)]
      · rw [preserves_region a (execute b s) r i (Or.inl isA),
          preserves_region b s r i (Or.inl isB),
          preserves_region b (execute a s) r i (Or.inl isB),
          preserves_region a s r i (Or.inl isA)]
  · funext d shape r
    simp only [regs, same_data a b s aReads, same_data b a s bReads, State.setReg]
    by_cases aValue : r = a.value
    · subst r
      simp [valueValue, valueIndex]
    · by_cases aIndex : r = a.index
      · subst r
        simp [aValue, indexValue, indexIndex]
      · by_cases bValue : r = b.value
        · subst r
          simp [Ne.symm valueValue, Ne.symm indexValue]
        · simp [aValue, aIndex, bValue]
  · simp [execute]
  · exact ((context a (execute b s)).1.trans (context b s).1).trans
      (((context b (execute a s)).1.trans (context a s).1).symm)
  · exact ((context a (execute b s)).2.trans (context b s).2).trans
      (((context b (execute a s)).2.trans (context a s).2).symm)

#axiomsClean preserves_region
#axiomsClean readback
#axiomsClean commute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.DenseCastCommutes

