import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryGradientWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 11500000

namespace QueryGradient

def upstreamBF (q k : Fin 128) : FP.Value .bf16 :=
  if q.val=5 ∧ k.val=0 then one16 else zero16

def gradLane (active : Bool) (lane : Fin 128) :=
  if active && decide (lane.val=0) then one16 else zero16

theorem seed_dot (q k : Fin 128) :
    wordDot 128 (gradLane (decide (q.val=5))) (gradLane (decide (k.val=0)))=upstreamWord q k := by
  by_cases query : q.val=5 <;> by_cases key : k.val=0 <;>
    simp only [upstreamWord,query,key,true_and,false_and,and_true,if_false,if_true,decide_true,decide_false] <;>
    decide +kernel

theorem widen_seed (q k : Fin 128) :
    FP.cast .fp32 .ieeeValue (upstreamBF q k)=upstreamWord q k := by
  by_cases query : q.val=5 <;> by_cases key : k.val=0 <;>
    simp only [upstreamBF,upstreamWord,query,key,true_and,false_and,and_true,if_false,if_true] <;>
    decide +kernel

theorem narrow_seed (q k : Fin 128) :
    FP.cast .bf16 .ieeeValue (upstreamWord q k)=upstreamBF q k := by
  by_cases query : q.val=5 <;> by_cases key : k.val=0 <;>
    simp only [upstreamBF,upstreamWord,query,key,true_and,false_and,and_true,if_false,if_true] <;>
    decide +kernel

#axiomsClean seed_dot
#axiomsClean widen_seed
#axiomsClean narrow_seed
end QueryGradient
end
end VeriTile.Triton.FP.BaddbmmMask
