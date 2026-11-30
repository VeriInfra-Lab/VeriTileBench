import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaValueEndDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

theorem newMlaValueEndDot_a_column : ∀ (g : Fin 2) (q : Fin 128),
    newMlaValueEndDotAddrA g.val 0 q.val=g.val*16384+q.val*128 := by decide +kernel

theorem newMlaValueEndDot_b_column : ∀ (g : Fin 2) (q : Fin 128),
    newMlaValueEndDotAddrB g.val q.val 0=q.val*512+g.val*128 := by decide +kernel

theorem newMlaValueEndDot_output (rest : Algebra Carrier) (s : State Carrier) (g : Fin 2)
    (p : ∀ q : Fin 128, (s.mem "candidate_vto_copy_1" (g.val*16384+q.val*128)).read .bf16 =
      value16 (Causal.prob Bool.true q 0))
    (v : ∀ i, (s.mem "input2" i).read .bf16=value16 (valueInput i)) :
    newMlaValueEndDotMatrix Bool.true rest s g.val (0,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (if g.val=0 then resultWord Bool.true else zero16)) := by
  let a := newMlaValueEndDotInputA s g.val
  let b := newMlaValueEndDotInputB s g.val
  let active := decide (g.val=0)
  have left (q : Fin 128) : a (0,q,PUnit.unit)=value16 (Causal.prob Bool.true q 0) := by
    change (s.mem "candidate_vto_copy_1" (newMlaValueEndDotAddrA g.val 0 q.val)).read .bf16=_
    rw [newMlaValueEndDot_a_column]
    exact p q
  have right (q : Fin 128) : b (q,0,PUnit.unit)=value16 (Causal.valueLane active q) := by
    change (s.mem "input2" (newMlaValueEndDotAddrB g.val q.val 0)).read .bf16=_
    rw [newMlaValueEndDot_b_column,v]
    have index : q.val*512+g.val*128=0 ↔ q.val=0 ∧ g.val=0 := by omega
    by_cases hg : g.val=0 <;> by_cases hq : q.val=0 <;>
      simp [Causal.valueLane,active,valueInput,index,hg,hq]
  have word : oracle rest 128 128 128 a b (0,0,PUnit.unit)=value32 (Causal.result32 Bool.true active) :=
    (ordered_words rest a b (0 : Fin 128) (0 : Fin 128)
      (fun q=>Causal.prob Bool.true q 0) (Causal.valueLane active) left right).trans
      (congrArg value32 (Causal.column_dot Bool.true active))
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 128 128 128 a b (0,0,PUnit.unit)))=_
  rw [word]
  change Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue (Causal.result32 Bool.true active)))=_
  rw [Causal.cast_result]
  simp [active]

#axiomsClean newMlaValueEndDot_output
end
end VeriTile.Triton.FP.BaddbmmMask
