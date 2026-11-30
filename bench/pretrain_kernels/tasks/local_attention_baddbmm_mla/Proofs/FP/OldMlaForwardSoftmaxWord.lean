import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardSoftmax
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.RowExecution

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

theorem oldMlaForwardSoftmax_first_tile (g : Fin 8) (j k : Fin 128) :
    oldMlaForwardSoftmaxTileAddress (g.val*16384+j.val) k.val = g.val*16384+k.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  have kh:=k.isLt
  unfold oldMlaForwardSoftmaxTileAddress
  omega

theorem oldMlaForwardSoftmax_first_query (g : Fin 8) (j : Fin 128) :
    oldMlaForwardSoftmaxQueryAddress (g.val*16384+j.val) = g.val*16384+j.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  unfold oldMlaForwardSoftmaxQueryAddress
  omega

theorem oldMlaForwardSoftmax_first_fits (g : Fin 8) (j : Fin 128) : g.val*16384+j.val < 131072 := by
  have gh:=g.isLt
  have jh:=j.isLt
  omega

theorem oldMlaForwardSoftmax_p_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (inside : g.val * 16384 + j.val < n)
    (words : ∀ k : Fin 128, (s.mem "vto_copy" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.true Bool.false k.val)) :
    (oldMlaForwardSoftmaxRun n (profile Bool.true rest) s).val.mem "vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) := by
  let out : Fin n := ⟨g.val*16384+j.val,inside⟩
  have row (k : Fin 128) : oldMlaForwardSoftmaxRows n s (out,k,PUnit.unit)=
      value32 (scoreAt Bool.true Bool.false k.val) := by
    unfold oldMlaForwardSoftmaxRows
    change (s.mem "vto_copy" (oldMlaForwardSoftmaxTileAddress (g.val*16384+j.val) k.val)).read .real=_
    rw [oldMlaForwardSoftmax_first_tile]
    exact words k
  have own : (s.mem "vto_copy" (oldMlaForwardSoftmaxQueryAddress out.val)).read .real=value32 (scoreAt Bool.true Bool.false j.val) := by
    change (s.mem "vto_copy" (oldMlaForwardSoftmaxQueryAddress (g.val*16384+j.val))).read .real=_
    rw [oldMlaForwardSoftmax_first_query]
    exact words j
  have normalized : oldMlaForwardSoftmaxRaw n (profile Bool.true rest) s out = value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false)) := by
    change normalizedEntry (profile Bool.true rest) (oldMlaForwardSoftmaxRows n s) out
      ((s.mem "vto_copy" (oldMlaForwardSoftmaxQueryAddress out.val)).read .real) = _
    rw [own]
    exact normalized_word Bool.true Bool.false rest _ out j row
  calc
    _ = Cell.mk .real (oldMlaForwardSoftmaxRaw n (profile Bool.true rest) s out) :=
      oldMlaForwardSoftmax_cell n (profile Bool.true rest) rfl s out
    _ = _ := congrArg (Cell.mk .real) normalized

theorem oldMlaForwardSoftmax_p (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (words : ∀ k : Fin 128, (s.mem "vto_copy" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.true Bool.false k.val)) :
    (oldMlaForwardSoftmaxRun 131072 (profile Bool.true rest) s).val.mem "vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) :=
  oldMlaForwardSoftmax_p_at 131072 rest s g j (oldMlaForwardSoftmax_first_fits g j) words

#axiomsClean oldMlaForwardSoftmax_p
end
end VeriTile.Triton.FP.BaddbmmMask
