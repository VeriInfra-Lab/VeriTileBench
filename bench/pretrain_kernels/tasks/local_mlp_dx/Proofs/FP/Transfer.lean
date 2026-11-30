import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

theorem after_store {M : Algebra Carrier} {code : List ComputeStmt} {s final : State Carrier}
    (reached : run M code s=some final) (selected : {t : State Carrier // run M code s=some t})
    (q : RegionName) (i : Nat) (word : Cell Carrier)
    (result : selected.val.mem q i=word) : final.mem q i=word := by
  have finalEq := Option.some.inj (reached.symm.trans selected.property)
  exact (congrArg (fun t : State Carrier=> t.mem q i) finalEq).trans result

theorem read_word {d : TileDType} {s : State Carrier} {q : RegionName} {i : Nat}
    {word : FP.Structural.Value Carrier d} (h : s.mem q i=Cell.mk d word) :
    (s.mem q i).read d=word := by
  rw [h]
  simp [Cell.read]

#axiomsClean after_store
#axiomsClean read_word
end
end VeriTile.Triton.FP.MLPBackwardDX
