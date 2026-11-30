import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.SourceGraph
import bench.support.FP.DenseTile
import VeriTile.Triton.Float.StructuralSafety

namespace VeriTile.Triton.FP.MoETopKRenorm

open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)

def matrixScatter {rows cols : Nat} (r : RegionName)
    (values : TileIndex [rows, cols] → Cell Carrier) (s : State Carrier) : State Carrier :=
  (TileShape.allIndices [rows, cols]).foldl
    (fun t i => t.write r (i.1.val * cols + i.2.1.val) (values i)) s

theorem matrixScatter_frame {rows cols : Nat} {r q : RegionName}
    (values : TileIndex [rows, cols] → Cell Carrier) (s : State Carrier)
    (off : Nat) (different : q ≠ r) :
    (matrixScatter r values s).mem q off = s.mem q off :=
  DenseTile.matrix_frame rows cols r values s q off (Or.inl different)

theorem matrixScatter_at {rows cols : Nat} (r : RegionName)
    (values : TileIndex [rows, cols] → Cell Carrier) (s : State Carrier)
    (row : Fin rows) (col : Fin cols) :
    (matrixScatter r values s).mem r (row.val * cols + col.val) =
      values (row, col, PUnit.unit) := by
  simpa only [matrixScatter, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
    DenseTile.read [rows, cols] r values s (row, col, PUnit.unit)

theorem safe_pure_list {α : Type} [Inhabited α] {M : Algebra α}
    {bounds : RegionName → Nat} {code : List ComputeStmt} {s : State α}
    (safe : ∀ stmt ∈ code, ∀ state : State α, Safety.stepSafe M bounds stmt state) :
    Safety.traceSafeList M bounds code s := by
  induction code generalizing s with
  | nil => exact Safety.traceSafeList_nil M bounds s
  | cons stmt rest ih =>
    refine Safety.traceSafeList_cons_intro (safe stmt List.mem_cons_self s) ?_
    intro next _
    apply ih
    intro member seen
    exact safe member (List.mem_cons_of_mem _ seen)

#axiomsClean matrixScatter_frame
#axiomsClean matrixScatter_at
#axiomsClean safe_pure_list

end VeriTile.Triton.FP.MoETopKRenorm
