import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryWitnessState

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 11500000

theorem newMlaQueryScoreGradDot_first_left (q k : Fin 128) :
    newMlaKeyScoreGradDotAddrA 0 q.val k.val=q.val*512+k.val := by
  have hq:=q.isLt
  have hk:=k.isLt
  unfold newMlaKeyScoreGradDotAddrA
  omega

theorem newMlaQueryScoreGradDot_first_right (i k : Fin 128) :
    newMlaKeyScoreGradDotAddrB 0 k.val i.val=i.val*128+k.val := by
  have hi:=i.isLt
  have hk:=k.isLt
  unfold newMlaKeyScoreGradDotAddrB
  omega

theorem newMlaQueryScoreGradDot_word (rest : Algebra Carrier) (s : State Carrier) (q key : Fin 128)
    (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (queryUpstream i))
    (values : ∀ i, (s.mem "input2" i).read .bf16=value16 (valueInput i)) :
    newMlaKeyScoreGradDotMatrix Bool.true rest s 0 (q,key,PUnit.unit)=Cell.mk .bf16
      (value16 (QueryGradient.upstreamBF q key)) := by
  let left := newMlaKeyScoreGradDotInputA s 0
  let right := newMlaKeyScoreGradDotInputB s 0
  have dl (j : Fin 128) : left (q,j,PUnit.unit)=value16 (QueryGradient.gradLane (decide (q.val=5)) j) := by
    change (s.mem "input3" (newMlaKeyScoreGradDotAddrA 0 q.val j.val)).read .bf16=_
    rw [newMlaQueryScoreGradDot_first_left,upstream]
    have a : q.val*512+j.val=2560 ↔ q.val=5 ∧ j.val=0 := by have := j.isLt; omega
    simp [queryUpstream,QueryGradient.gradLane,a]
  have dr (j : Fin 128) : right (j,key,PUnit.unit)=value16 (QueryGradient.gradLane (decide (key.val=0)) j) := by
    change (s.mem "input2" (newMlaKeyScoreGradDotAddrB 0 j.val key.val)).read .bf16=_
    rw [newMlaQueryScoreGradDot_first_right,values]
    have a : key.val*128+j.val=0 ↔ key.val=0 ∧ j.val=0 := by omega
    simp [valueInput,QueryGradient.gradLane,a]
  have raw : oracle rest 128 128 128 left right (q,key,PUnit.unit)=value32 (QueryGradient.upstreamWord q key) :=
    (ordered_words rest left right q key (QueryGradient.gradLane (decide (q.val=5))) (QueryGradient.gradLane (decide (key.val=0)))
      dl dr).trans (congrArg value32 (QueryGradient.seed_dot q key))
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 128 128 128 left right (q,key,PUnit.unit)))=_
  rw [raw]
  exact congrArg (Cell.mk .bf16) (congrArg value16 (QueryGradient.narrow_seed q key))

#axiomsClean newMlaQueryScoreGradDot_word
end
end VeriTile.Triton.FP.BaddbmmMask
