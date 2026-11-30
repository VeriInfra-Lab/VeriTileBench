import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardSoftmax
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.RowExecution

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

theorem newMlaForwardSoftmax_first_tile (g : Fin 8) (j k : Fin 128) :
    newMlaForwardSoftmaxTileAddress (g.val*16384+j.val) k.val = g.val*16384+k.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  have kh:=k.isLt
  unfold newMlaForwardSoftmaxTileAddress
  omega

theorem newMlaForwardSoftmax_first_query (g : Fin 8) (j : Fin 128) :
    newMlaForwardSoftmaxQueryAddress (g.val*16384+j.val) = g.val*16384+j.val := by
  have gh:=g.isLt
  have jh:=j.isLt
  unfold newMlaForwardSoftmaxQueryAddress
  omega

theorem newMlaForwardSoftmax_first_fits (g : Fin 8) (j : Fin 128) : g.val*16384+j.val < 131072 := by
  have gh:=g.isLt
  have jh:=j.isLt
  omega

theorem newMlaForwardSoftmax_p_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (inside : g.val * 16384 + j.val < n)
    (words : ∀ k : Fin 128, (s.mem "candidate_vmasked_fill" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.true Bool.true k.val)) :
    (newMlaForwardSoftmaxRun n (profile Bool.true rest) s).val.mem "candidate_vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true))) := by
  let out : Fin n := ⟨g.val*16384+j.val,inside⟩
  have row (k : Fin 128) : newMlaForwardSoftmaxRows n s (out,k,PUnit.unit)=
      value32 (scoreAt Bool.true Bool.true k.val) := by
    unfold newMlaForwardSoftmaxRows
    change (s.mem "candidate_vmasked_fill" (newMlaForwardSoftmaxTileAddress (g.val*16384+j.val) k.val)).read .real=_
    rw [newMlaForwardSoftmax_first_tile]
    exact words k
  have own : (s.mem "candidate_vmasked_fill" (newMlaForwardSoftmaxQueryAddress out.val)).read .real=value32 (scoreAt Bool.true Bool.true j.val) := by
    change (s.mem "candidate_vmasked_fill" (newMlaForwardSoftmaxQueryAddress (g.val*16384+j.val))).read .real=_
    rw [newMlaForwardSoftmax_first_query]
    exact words j
  have normalized : newMlaForwardSoftmaxRaw n (profile Bool.true rest) s out = value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true)) := by
    change normalizedEntry (profile Bool.true rest) (newMlaForwardSoftmaxRows n s) out
      ((s.mem "candidate_vmasked_fill" (newMlaForwardSoftmaxQueryAddress out.val)).read .real) = _
    rw [own]
    exact normalized_word Bool.true Bool.true rest _ out j row
  calc
    _ = Cell.mk .real (newMlaForwardSoftmaxRaw n (profile Bool.true rest) s out) :=
      newMlaForwardSoftmax_cell n (profile Bool.true rest) rfl s out
    _ = _ := congrArg (Cell.mk .real) normalized

theorem newMlaForwardSoftmax_p (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (words : ∀ k : Fin 128, (s.mem "candidate_vmasked_fill" (g.val*16384+k.val)).read .real=
      value32 (scoreAt Bool.true Bool.true k.val)) :
    (newMlaForwardSoftmaxRun 131072 (profile Bool.true rest) s).val.mem "candidate_vsoftmax" (g.val*16384+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true))) :=
  newMlaForwardSoftmax_p_at 131072 rest s g j (newMlaForwardSoftmax_first_fits g j) words

#axiomsClean newMlaForwardSoftmax_p
end
end VeriTile.Triton.FP.BaddbmmMask
