import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientScoreGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularUniformSeed

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem oldGradientScoreGradDot_first_left (g : Fin 2) (q k : Fin 128) :
    oldGradientScoreGradDotAddrA g.val q.val k.val = q.val*2048+g.val*128+k.val := by
  have hg:=g.isLt
  have hq:=q.isLt
  have hk:=k.isLt
  unfold oldGradientScoreGradDotAddrA
  omega

theorem oldGradientScoreGradDot_uniform_word (rest : Algebra Carrier) (s : State Carrier)
    (seed : Fin 128) (g : Fin 2) (q k : Fin 128)
    (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (regularGradInput seed.val i))
    (values : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    oldGradientScoreGradDotMatrix Bool.false rest s g.val (q,k,PUnit.unit)=
      Cell.mk .bf16 (value16 (RegularUniform.upstreamBF16 seed g q k)) := by
  let a := oldGradientScoreGradDotInputA s g.val
  let b := oldGradientScoreGradDotInputB s g.val
  have av (j : Fin 128) : a (q,j,PUnit.unit)=value16 (KeyGradient.gradLane (RegularGradient.hasUpstream seed g q) j) := by
    change (s.mem "input3" (oldGradientScoreGradDotAddrA g.val q.val j.val)).read .bf16=_
    rw [oldGradientScoreGradDot_first_left,upstream]
    have eq : q.val*2048+g.val*128+j.val=seed.val*2048 ↔ (g.val=0 ∧ q=seed) ∧ j.val=0 := by
      rw [Fin.ext_iff]
      have hg:=g.isLt
      have hq:=q.isLt
      have hj:=j.isLt
      omega
    simp [regularGradInput,KeyGradient.gradLane,RegularGradient.hasUpstream,eq]
  have bv (j : Fin 128) : b (j,k,PUnit.unit)=value16 one16 := values _
  have dot := (ordered_words rest a b q k (KeyGradient.gradLane (RegularGradient.hasUpstream seed g q))
    (fun _=>one16) av bv).trans
      (congrArg value32 (RegularUniform.seed_dot seed g q k))
  change oracle rest 128 128 128 a b (q,k,PUnit.unit)=value32 (RegularUniform.upstreamFP32 seed g q k) at dot
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16
    (oracle rest 128 128 128 a b (q,k,PUnit.unit)))=_
  rw [dot]
  exact congrArg (fun x=>Cell.mk .bf16 (value16 x)) (RegularUniform.seed_narrow seed g q k)

#axiomsClean oldGradientScoreGradDot_uniform_word
end
end VeriTile.Triton.FP.BaddbmmMask
