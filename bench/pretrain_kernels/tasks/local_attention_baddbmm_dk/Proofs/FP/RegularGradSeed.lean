import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradNumerics
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyDotWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

namespace RegularGradient

def hasUpstream (seed : Fin 128) (g : Fin 2) (q : Fin 128) : Bool :=
  decide (g.val=0 ∧ q=seed)

def upstreamFP32 (seed : Fin 128) (g : Fin 2) (q k : Fin 128) :=
  if hasUpstream seed g q && decide (k.val=0) then one32 else zero32

def upstreamBF16 (seed : Fin 128) (g : Fin 2) (q k : Fin 128) :=
  if hasUpstream seed g q && decide (k.val=0) then one16 else zero16

theorem seed_dot (seed : Fin 128) (g : Fin 2) (q k : Fin 128) :
    wordDot 128 (KeyGradient.gradLane (hasUpstream seed g q))
      (KeyGradient.gradLane (decide (k.val=0)))=upstreamFP32 seed g q k := by
  cases h : hasUpstream seed g q <;> by_cases hk : k.val=0 <;>
    simp only [upstreamFP32,h,hk,decide_true,decide_false,Bool.true_and,Bool.false_and,if_true,if_false] <;>
    decide +kernel

theorem seed_narrow (seed : Fin 128) (g : Fin 2) (q k : Fin 128) :
    FP.cast .bf16 .ieeeValue (upstreamFP32 seed g q k)=upstreamBF16 seed g q k := by
  unfold upstreamFP32 upstreamBF16
  split <;> decide +kernel

theorem seed_widen (seed : Fin 128) (g : Fin 2) (q k : Fin 128) :
    FP.cast .fp32 .ieeeValue (upstreamBF16 seed g q k)=upstreamFP32 seed g q k := by
  unfold upstreamFP32 upstreamBF16
  split <;> decide +kernel

theorem key_seed (q k : Fin 128) :
    upstreamFP32 1 0 q k=KeyGradient.upstreamWord q k := by
  by_cases h:q.val=1 <;> by_cases hk:k.val=0 <;>
    simp [upstreamFP32,hasUpstream,KeyGradient.upstreamWord,Fin.ext_iff,h,hk]

theorem query_seed (q k : Fin 128) :
    upstreamFP32 5 0 q k=QueryGradient.upstreamWord q k := by
  by_cases h:q.val=5 <;> by_cases hk:k.val=0 <;>
    simp [upstreamFP32,hasUpstream,QueryGradient.upstreamWord,Fin.ext_iff,h,hk]

theorem second_head_seed (seed q k : Fin 128) : upstreamFP32 seed 1 q k=zero32 := by
  simp [upstreamFP32,hasUpstream]

theorem silent_row (candidate : Bool) (q : Fin 128) :
    (List.finRange 128).foldl (fun acc k=>FP.add .ieeeValue acc
      (FP.mul .ieeeValue zero32 (KeyGradient.probability32 candidate q k))) zero32 = zero32 := by
  apply fold_fixed
  intro k _
  rw [KeyGradient.zero_gradient,zero_add_zero]

#axiomsClean seed_dot
#axiomsClean key_seed
#axiomsClean query_seed
#axiomsClean silent_row
end RegularGradient

end
end VeriTile.Triton.FP.BaddbmmMask
