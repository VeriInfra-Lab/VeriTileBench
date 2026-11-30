import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

theorem leftLayout128 (g : Nat) (row : Fin 128) (lane : Fin 128) :
    let i := g % 8 * 16384 + row.val * 128 + lane.val
    i / 65536 % 2 * 65536 + i / 16384 % 4 * 16384 + i / 128 % 128 * 128 + i % 128 =
      g % 8 * 16384 + row.val * 128 + lane.val := by
  have hg : g % 8 < 8 := Nat.mod_lt g (by decide)
  have hr := row.isLt
  have hl := lane.isLt
  dsimp only
  omega

#axiomsClean leftLayout128

theorem leftLayout192 (g : Nat) (row : Fin 128) (lane : Fin 192) :
    let i := g % 8 * 24576 + row.val * 192 + lane.val
    i / 98304 % 2 * 98304 + i / 24576 % 4 * 24576 + i / 192 % 128 * 192 + i % 192 =
      g % 8 * 24576 + row.val * 192 + lane.val := by
  have hg : g % 8 < 8 := Nat.mod_lt g (by decide)
  have hr := row.isLt
  have hl := lane.isLt
  dsimp only
  omega

#axiomsClean leftLayout192

theorem rightTranspose192 (g : Nat) (lane : Fin 192) (col : Fin 128) :
    let i := g % 8 * 24576 + lane.val * 128 + col.val
    i / 98304 % 2 * 98304 + i / 24576 % 4 * 24576 + i % 128 * 192 + i / 128 % 192 =
      g % 8 * 24576 + col.val * 192 + lane.val := by
  have hg : g % 8 < 8 := Nat.mod_lt g (by decide)
  have hl := lane.isLt
  have hc := col.isLt
  dsimp only
  omega

#axiomsClean rightTranspose192

end
end VeriTile.Triton.FP.TEMlaPair.Forward
