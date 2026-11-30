import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortResult
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

def wordEq (a b : Word) : Bool := FP.eq .ieeeValue a.f32 b.f32
def wordLt (a b : Word) : Bool := FP.lt .ieeeValue a.f32 b.f32

theorem rankModel_eq_model (rest : Algebra Word) :
    rankModel (model rest) wordEq wordLt = model rest := by
  let base := model rest
  have eq : (fun p dtype => if dtype = .real then some wordEq else base.compareEq p dtype) =
      base.compareEq := by
    funext p dtype
    by_cases real : dtype = .real
    · subst dtype
      rfl
    · exact if_neg real
  have lt : (fun p dtype => if dtype = .real then some wordLt else base.compareLt p dtype) =
      base.compareLt := by
    funext p dtype
    by_cases real : dtype = .real
    · subst dtype
      rfl
    · exact if_neg real
  have load : id = base.fp32Load := funext fun x => (load_fp32 rest x).symm
  change rankModel base wordEq wordLt = base
  unfold rankModel
  rw [eq, lt, load]

theorem values_exec (rest : Algebra Word) (d : Regions) (bounds : RegionName → Nat)
    (fit : SortBounds d bounds) (s : State Word) (data : Clean Word)
    (cells : ∀ i : Fin 512, (s.mem d.clean i.val).read .real = data i) :
    ∃ t, Trace (model rest) bounds (valueSource 512 d).surfaceBody s t ∧
      Frames [(d.value, 512)] s t ∧
      ∀ i : Fin 512, t.mem d.value i.val =
        Cell.mk .real (storedRankValue (model rest) data (sortedCount wordEq wordLt data) i) := by
  simpa only [rankModel_eq_model] using sort_values (model rest) wordEq wordLt d bounds fit s data cells

theorem indices_exec (rest : Algebra Word) (d : Regions) (bounds : RegionName → Nat)
    (fit : SortBounds d bounds) (s : State Word) (data : Clean Word)
    (cells : ∀ i : Fin 512, (s.mem d.clean i.val).read .real = data i) :
    ∃ t, Trace (model rest) bounds (indexSource 512 d).surfaceBody s t ∧
      Frames [(d.index, 512)] s t ∧
      ∀ i : Fin 512, t.mem d.index i.val =
        Cell.mk .int (sortedCount wordEq wordLt data (i, PUnit.unit)) := by
  simpa only [rankModel_eq_model] using sort_indices (model rest) wordEq wordLt d bounds fit s data cells

#axiomsClean rankModel_eq_model
#axiomsClean values_exec
#axiomsClean indices_exec

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
