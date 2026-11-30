import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardSoftmaxWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardSoftmax
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalRowExecution

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

theorem newForwardSoftmax_causal_tile (g : Fin 32) (q j k : Fin 128) :
    newForwardSoftmaxTileAddress (g.val*16384+q.val*128+j.val) k.val = g.val*16384+q.val*128+k.val := by
  have gh:=g.isLt
  have qh:=q.isLt
  have jh:=j.isLt
  have kh:=k.isLt
  unfold newForwardSoftmaxTileAddress
  omega

theorem newForwardSoftmax_causal_query (g : Fin 32) (q j : Fin 128) :
    newForwardSoftmaxQueryAddress (g.val*16384+q.val*128+j.val) = g.val*16384+q.val*128+j.val := by
  have gh:=g.isLt
  have qh:=q.isLt
  have jh:=j.isLt
  unfold newForwardSoftmaxQueryAddress
  omega

theorem newForwardSoftmax_causal_fits (g : Fin 32) (q j : Fin 128) : g.val*16384+q.val*128+j.val < 524288 := by
  have gh:=g.isLt
  have qh:=q.isLt
  have jh:=j.isLt
  omega

theorem newForwardSoftmax_causal_p_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (inside : g.val * 16384 + q.val * 128 + j.val < n)
    (words : ∀ k : Fin 128, (s.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+k.val)).read .real=
      value32 (Causal.score Bool.false Bool.true q k)) :
    (newForwardSoftmaxRun n (profile Bool.false rest) s).val.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q)))) := by
  let out : Fin n := ⟨g.val*16384+q.val*128+j.val,inside⟩
  have row (k : Fin 128) : newForwardSoftmaxRows n s (out,k,PUnit.unit)=
      value32 (Causal.score Bool.false Bool.true q k) := by
    unfold newForwardSoftmaxRows
    change (s.mem "candidate_vmasked_fill" (newForwardSoftmaxTileAddress (g.val*16384+q.val*128+j.val) k.val)).read .real=_
    rw [newForwardSoftmax_causal_tile]
    exact words k
  have own : (s.mem "candidate_vmasked_fill" (newForwardSoftmaxQueryAddress out.val)).read .real=value32 (Causal.score Bool.false Bool.true q j) := by
    change (s.mem "candidate_vmasked_fill" (newForwardSoftmaxQueryAddress (g.val*16384+q.val*128+j.val))).read .real=_
    rw [newForwardSoftmax_causal_query]
    exact words j
  have normalized : newForwardSoftmaxRaw n (profile Bool.false rest) s out = value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q))) := by
    change normalizedEntry (profile Bool.false rest) (newForwardSoftmaxRows n s) out
      ((s.mem "candidate_vmasked_fill" (newForwardSoftmaxQueryAddress out.val)).read .real) = _
    rw [own]
    exact Causal.normalized_word Bool.false Bool.true rest _ out q j row
  calc
    _ = Cell.mk .real (newForwardSoftmaxRaw n (profile Bool.false rest) s out) :=
      newForwardSoftmax_cell n (profile Bool.false rest) rfl s out
    _ = _ := congrArg (Cell.mk .real) normalized

theorem newForwardSoftmax_causal_p (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (words : ∀ k : Fin 128, (s.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+k.val)).read .real=
      value32 (Causal.score Bool.false Bool.true q k)) :
    (newForwardSoftmaxRun 524288 (profile Bool.false rest) s).val.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val) =
      Cell.mk .real (value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q)))) :=
  newForwardSoftmax_causal_p_at 524288 rest s g q j (newForwardSoftmax_causal_fits g q j) words

#axiomsClean newForwardSoftmax_causal_p
end
end VeriTile.Triton.FP.BaddbmmMask
