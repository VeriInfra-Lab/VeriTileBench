import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseFlags
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Frames Window Outside)
noncomputable section

theorem one_write {α : Type} {source target : State α} (region : RegionName) (width : Nat)
    (frame : ∀ r p, Or (r ≠ region) (width ≤ p) → target.mem r p=source.mem r p) :
    Frames [(region,width)] source target :=
  fun r p ext=>frame r p (ext (region,width) (by simp))

theorem outside_write {α : Type} {s t : State α} {write r : RegionName} {width : Nat}
    (frame : Frames [(write,width)] s t) (distinct : r≠write) (i : Nat) :
    t.mem r i=s.mem r i := by
  apply frame
  intro loc present
  simp only [List.mem_singleton] at present
  subst loc
  exact Or.inl distinct

theorem outside_of_region (writes : List Window) (r : RegionName) (i : Nat)
    (no : r ∉ writes.map Prod.fst) : Outside writes r i := by
  intro loc present
  exact Or.inl (fun eq=>no (List.mem_map.mpr ⟨loc,present,eq.symm⟩))

def inputFlags {α : Type} [Inhabited α] (s : State α) : Fin 127→Bool :=
  fun i=>decide ((s.mem "input0" i.val).read .int=2)

end
end VeriTile.Triton.FP.MTPBoundary
