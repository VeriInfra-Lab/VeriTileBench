import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardSoftmax
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.RowExecution

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

theorem oldForwardSoftmax_first_tile (g : Fin 32) (j k : Fin 128) :
    oldForwardSoftmaxTileAddress (g.val*16384+j.val) k.val = g.val*16384+k.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  have kh:=k.isLt
  unfold oldForwardSoftmaxTileAddress
  omega

theorem oldForwardSoftmax_first_query (g : Fin 32) (j : Fin 128) :
    oldForwardSoftmaxQueryAddress (g.val*16384+j.val) = g.val*16384+j.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  unfold oldForwardSoftmaxQueryAddress
  omega

theorem oldForwardSoftmax_first_fits (g : Fin 32) (j : Fin 128) : g.val*16384+j.val < 524288 := by
  have gh:=g.isLt
  have jh:=j.isLt
  omega

theorem oldForwardSoftmax_p_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (j : Fin 128)
    (inside : g.val * 16384 + j.val < n)
    (words : ∀ k : Fin 128, (s.mem "vto_copy" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.false Bool.false k.val)) :
    (oldForwardSoftmaxRun n (profile Bool.false rest) s).val.mem "vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) := by
  let out : Fin n := ⟨g.val*16384+j.val,inside⟩
  have row (k : Fin 128) : oldForwardSoftmaxRows n s (out,k,PUnit.unit)=
      value32 (scoreAt Bool.false Bool.false k.val) := by
    unfold oldForwardSoftmaxRows
    change (s.mem "vto_copy" (oldForwardSoftmaxTileAddress (g.val*16384+j.val) k.val)).read .real=_
    rw [oldForwardSoftmax_first_tile]
    exact words k
  have own : (s.mem "vto_copy" (oldForwardSoftmaxQueryAddress out.val)).read .real=value32 (scoreAt Bool.false Bool.false j.val) := by
    change (s.mem "vto_copy" (oldForwardSoftmaxQueryAddress (g.val*16384+j.val))).read .real=_
    rw [oldForwardSoftmax_first_query]
    exact words j
  have normalized : oldForwardSoftmaxRaw n (profile Bool.false rest) s out = value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false)) := by
    change normalizedEntry (profile Bool.false rest) (oldForwardSoftmaxRows n s) out
      ((s.mem "vto_copy" (oldForwardSoftmaxQueryAddress out.val)).read .real) = _
    rw [own]
    exact normalized_word Bool.false Bool.false rest _ out j row
  calc
    _ = Cell.mk .real (oldForwardSoftmaxRaw n (profile Bool.false rest) s out) :=
      oldForwardSoftmax_cell n (profile Bool.false rest) rfl s out
    _ = _ := congrArg (Cell.mk .real) normalized

theorem oldForwardSoftmax_p (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (j : Fin 128)
    (words : ∀ k : Fin 128, (s.mem "vto_copy" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.false Bool.false k.val)) :
    (oldForwardSoftmaxRun 524288 (profile Bool.false rest) s).val.mem "vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) :=
  oldForwardSoftmax_p_at 524288 rest s g j (oldForwardSoftmax_first_fits g j) words

#axiomsClean oldForwardSoftmax_p
end
end VeriTile.Triton.FP.BaddbmmMask
