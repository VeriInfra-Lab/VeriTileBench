import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.BatchLoadLayout

namespace VeriTile.Triton.FP.TEMlaPair.Forward

/-- The value operand interleaves four 128-column heads per row within each batch. -/
theorem valueRightLayout (group : Nat) (row col : Fin 128) :
    let i := group % 8 * 16384 + row.val * 128 + col.val
    i / 65536 % 2 * 65536 + i / 128 % 128 * 512 +
      i / 16384 % 4 * 128 + i % 128 =
      group % 8 / 4 * 65536 + row.val * 512 + group % 4 * 128 + col.val := by
  have groupBound : group % 8 < 8 := Nat.mod_lt group (by decide)
  have rowBound := row.isLt
  have colBound := col.isLt
  dsimp only
  omega

#axiomsClean valueRightLayout

end VeriTile.Triton.FP.TEMlaPair.Forward
