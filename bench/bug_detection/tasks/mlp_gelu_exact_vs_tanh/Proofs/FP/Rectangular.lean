import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.MatrixTrace

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.MoETopKRenorm (matrixScatter)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4300000

/-- The same rectangular store expressed through its address inverse. -/
def rectangularWrite {rows cols : Nat} (region : RegionName)
    (values : TileIndex [rows,cols] → Cell Carrier) (s : State Carrier) : State Carrier :=
  {s with mem := fun q off=>
    if present : q=region ∧ off<rows*cols then values (DenseTile.matrixIndex rows cols off present.2)
    else s.mem q off}

private theorem register_and_grid (xs : List ι) (r : RegionName) (off : ι → Nat)
    (value : ι → Cell Carrier) (s : State Carrier) :
    let d := xs.foldl (fun t i=>t.write r (off i) (value i)) s
    d.numPids=s.numPids ∧ d.undef=s.undef := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih => exact ih (s.write r (off i) (value i))

private theorem state_eq (a b : State Carrier) (mem : a.mem=b.mem) (regs : a.regs=b.regs)
    (pids : a.pids=b.pids) (grid : a.numPids=b.numPids) (undef : a.undef=b.undef) : a=b := by
  cases a
  cases b
  simp_all

theorem rectangular_eq {rows cols : Nat} (r : RegionName) (vs : TileIndex [rows,cols] → Cell Carrier)
    (s : State Carrier) : matrixScatter r vs s=rectangularWrite r vs s := by
  refine state_eq _ _ ?_ ?_ ?_ ?_ ?_
  · funext q off
    change (matrixScatter r vs s).mem q off =
      (if present : q=r ∧ off<rows*cols then vs (DenseTile.matrixIndex rows cols off present.2) else s.mem q off)
    by_cases inside : off<rows*cols
    · by_cases same : q=r
      · subst q
        rw [dif_pos (show r=r ∧ off<rows*cols from ⟨rfl,inside⟩)]
        exact DenseTile.matrix_at_explicit rows cols r vs s off inside
      · rw [dif_neg (fun (h : q=r ∧ off<rows*cols)=>same h.1)]
        exact DenseTile.matrix_frame rows cols r vs s q off (Or.inl same)
    · rw [dif_neg (fun (h : q=r ∧ off<rows*cols)=>inside h.2)]
      exact DenseTile.matrix_frame rows cols r vs s q off (Or.inr (Nat.le_of_not_gt inside))
  · exact State.scatter_regs r (fun (i : TileIndex [rows,cols])=>i.1.val*cols+i.2.1.val) vs _ s
  · exact State.scatter_pids r (fun (i : TileIndex [rows,cols])=>i.1.val*cols+i.2.1.val) vs _ s
  · exact (register_and_grid _ r (fun (i : TileIndex [rows,cols])=>i.1.val*cols+i.2.1.val) vs s).1
  · exact (register_and_grid _ r (fun (i : TileIndex [rows,cols])=>i.1.val*cols+i.2.1.val) vs s).2

#axiomsClean rectangular_eq
end
end VeriTile.Triton.FP.GeluComparison
