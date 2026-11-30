import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.NaNOrder
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Nan
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainCleanMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIsnanMap
namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.RouterScratch
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 9000000

abbrev selected (rest : Algebra Value32) := model (backend rest) numberEq numberLt

theorem quiet_literal (rest : Algebra Value32) (scratch : Scratch) (s : State Value32) :
    (plainNanRun (selected rest) scratch s).val.mem scratch.nan 0 = Cell.mk .real (FP.Value.qNaN .fp32) := by
  simp only [plainNanRun]
  have singleton : TileShape.allIndices [1]=[(0,PUnit.unit)] := rfl
  simp only [singleton,List.foldl_cons,List.foldl_nil,State.write_same]
  rfl

private theorem dense_address (n : Nat) (fit : n ≤ 32768) (i : Fin n) :
    ((i.val/128)%256)*128 + i.val%128 = i.val := by
  have h := i.isLt
  omega

theorem original_nan_flag (rows : Nat) (fits : rows≤32768)
    (rest : Algebra Value32) (scratch : Scratch) (s : State Value32) (i : Fin rows) :
    (plainIsnanRun rows (backend rest) numberEq numberLt scratch s).val.mem scratch.isnan i.val =
      Cell.mk .bool (!numberEq ((s.mem scratch.sigmoid i.val).read .real) ((s.mem scratch.sigmoid i.val).read .real)) := by
  simp only [plainIsnanRun]
  rw [dense_at rows scratch.isnan _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,dense_address rows fits i]
  try rfl

theorem original_clean_word (rows : Nat) (fits : rows≤32768)
    (rest : Algebra Value32) (scratch : Scratch) (s : State Value32) (i : Fin rows)
    (flag : (s.mem scratch.isnan i.val).read .bool =
      !numberEq ((s.mem scratch.sigmoid i.val).read .real) ((s.mem scratch.sigmoid i.val).read .real))
    (quiet : (s.mem scratch.nan 0).read .real = FP.Value.qNaN .fp32) :
    (plainCleanRun rows (backend rest) numberEq numberLt scratch s).val.mem scratch.clean i.val =
      Cell.mk .real (canonicalNaN ((s.mem scratch.sigmoid i.val).read .real)) := by
  simp only [plainCleanRun]
  rw [dense_at rows scratch.clean _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,dense_address rows fits i,flag,quiet]
  unfold canonicalNaN
  change Cell.mk .real (if (!numberEq ((s.mem scratch.sigmoid i.val).read .real)
      ((s.mem scratch.sigmoid i.val).read .real)) = Bool.true then FP.Value.qNaN .fp32
      else (s.mem scratch.sigmoid i.val).read .real) = _
  split <;> rename_i h <;> simp_all

#axiomsClean quiet_literal
#axiomsClean original_nan_flag
#axiomsClean original_clean_word
end
end VeriTile.Triton.FP.FusedRoute.Exact
