import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def dotOffset (group : Nat) (i : TileIndex [128,128]) : Nat :=
  group *16384+i.1.val*128+i.2.1.val

theorem offset_injective (group : Nat) :
    Function.Injective (dotOffset group) := by
  rintro ⟨r,c,⟨⟩⟩ ⟨u,v,⟨⟩⟩ h
  have rc:=c.isLt
  have rv:=v.isLt
  unfold dotOffset at h
  have a : r=u := Fin.ext (by simp only at h; omega)
  have b : c=v := Fin.ext (by simp only at h; omega)
  cases a
  cases b
  rfl

theorem dot_offset_lt (group limit : Nat) (h : group<limit) (i : TileIndex [128,128]) :
    dotOffset group i < limit*16384 := by
  have hr:=i.1.isLt
  have hc:=i.2.1.isLt
  unfold dotOffset
  omega

theorem dot_offset_start (group : Nat) (i : TileIndex [128,128]) :
    group*16384≤dotOffset group i := by unfold dotOffset; omega

structure DotAxes (depth : Nat) (r c l : RegName) (s : State Carrier) : Prop where
  row : s.regs .nat [128] r=some (fun i=>i.1.val)
  col : s.regs .nat [128] c=some (fun i=>i.1.val)
  lane : s.regs .nat [depth] l=some (fun i=>i.1.val)

theorem dot_write_frame (group : Nat) (target : RegionName) (values : TileIndex [128,128] → Cell Carrier)
    (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ target) (Or (i < group*16384) ((group+1)*16384 ≤ i))) :
    ((TileShape.allIndices [128,128]).foldl (fun t j=>t.write target (dotOffset group j) (values j)) s).mem r i =
      s.mem r i := by
  apply State.scatter_frame
  rcases outside with h | h | h
  · exact Or.inl h
  · exact Or.inr (fun j _ eq=>(Nat.not_lt_of_ge (dot_offset_start group j)) (eq ▸ h))
  · exact Or.inr (fun j _ eq=>(Nat.not_lt_of_ge h) (eq.symm ▸ dot_offset_lt group (group+1) (by omega) j))

end
end VeriTile.Triton.FP.BaddbmmMask
