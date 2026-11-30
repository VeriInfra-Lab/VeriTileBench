import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9800000

namespace Causal

def valueLane (firstGroup : Bool) (q : Fin 128) : FP.Value .bf16 :=
  if firstGroup && decide (q.val=0) then one16 else zero16

def result32 (candidate firstGroup : Bool) : FP.Value .fp32 :=
  if !candidate && firstGroup then one32 else zero32

theorem probability_times_zero : ∀ (n : Fin 129) (kept : Bool), 0<n.val →
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue
        (FP.div .ieeeValue (if kept then one32 else zero32) (countWord n.val))))
      (FP.cast .fp32 .ieeeValue zero16) = zero32 := by
  decide +kernel

theorem inactive_product (candidate : Bool) (q k : Fin 128) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (prob candidate q k))
      (FP.cast .fp32 .ieeeValue zero16)=zero32 := by
  let n : Fin 129 := ⟨count candidate q,Nat.lt_succ_of_le (count_bound candidate q)⟩
  exact probability_times_zero n (keeps candidate q k) (positive_count candidate q)

theorem first_lane (candidate firstGroup : Bool) :
    FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (prob candidate 0 0))
        (FP.cast .fp32 .ieeeValue (valueLane firstGroup 0))) =
      result32 candidate firstGroup := by
  cases candidate <;> cases firstGroup <;> decide +kernel

theorem result_kept (candidate firstGroup : Bool) :
    FP.add .ieeeValue (result32 candidate firstGroup) zero32=result32 candidate firstGroup := by
  cases candidate <;> cases firstGroup <;> decide +kernel

theorem column_dot (candidate firstGroup : Bool) :
    wordDot 128 (fun q=>prob candidate q 0) (valueLane firstGroup) =
      result32 candidate firstGroup := by
  rw [wordDot,List.finRange_succ,List.foldl_cons,first_lane]
  apply fold_fixed
  intro q mem
  obtain ⟨index,_,rfl⟩ := List.mem_map.mp mem
  have nz : index.succ.val≠0 := by simp
  simp only [valueLane,nz,decide_false,Bool.and_false,Bool.false_eq_true,if_false]
  rw [inactive_product,result_kept]

theorem cast_result (candidate firstGroup : Bool) :
    FP.cast .bf16 .ieeeValue (result32 candidate firstGroup) =
      if firstGroup then resultWord candidate else zero16 := by
  cases candidate <;> cases firstGroup <;> decide +kernel

#axiomsClean probability_times_zero
#axiomsClean inactive_product
#axiomsClean column_dot
end Causal
end
end VeriTile.Triton.FP.BaddbmmMask
