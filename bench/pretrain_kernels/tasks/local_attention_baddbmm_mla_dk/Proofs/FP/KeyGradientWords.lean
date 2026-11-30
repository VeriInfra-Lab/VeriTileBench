import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace KeyGradient

def probability32 (candidate : Bool) (q k : Fin 128) : FP.Value .fp32 :=
  FP.div .ieeeValue (Causal.exponent candidate q k) (Causal.countWord (Causal.count candidate q))

def upstreamWord (q k : Fin 128) : FP.Value .fp32 :=
  if q.val=1 ∧ k.val=0 then one32 else zero32

def half : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f000000
def quarter : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3e800000

def innerWord (candidate : Bool) (q : Fin 128) : FP.Value .fp32 :=
  if candidate=Bool.false ∧ q.val=1 then half else zero32

theorem multiply_zero : ∀ (n : Fin 129) (kept : Bool), 0<n.val →
    FP.mul .ieeeValue zero32
      (FP.div .ieeeValue (if kept then one32 else zero32) (Causal.countWord n.val))=zero32 := by
  decide +kernel

theorem zero_gradient (candidate : Bool) (q k : Fin 128) :
    FP.mul .ieeeValue zero32 (probability32 candidate q k)=zero32 := by
  let n : Fin 129 := ⟨Causal.count candidate q,Nat.lt_succ_of_le (Causal.count_bound candidate q)⟩
  exact multiply_zero n (Causal.keeps candidate q k) (Causal.positive_count candidate q)

theorem weighted_zero (candidate : Bool) (q k : Fin 128) (h : ¬(q.val=1 ∧ k.val=0)) :
    FP.mul .ieeeValue (upstreamWord q k) (probability32 candidate q k)=zero32 := by
  simpa only [upstreamWord,if_neg h] using zero_gradient candidate q k

theorem active_old : probability32 Bool.false 1 0=half := by decide +kernel
theorem active_new : probability32 Bool.true 1 0=zero32 := by decide +kernel

theorem initial_term (candidate : Bool) (q : Fin 128) :
    FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (upstreamWord q 0) (probability32 candidate q 0))=innerWord candidate q := by
  by_cases active : q.val=1
  · have hq : q=(1 : Fin 128) := Fin.ext active
    subst q
    cases candidate <;> decide +kernel
  · rw [weighted_zero candidate q 0 (fun h=>active h.1)]
    simp [innerWord,active,zero_add_zero]

theorem accumulator_fixed (candidate : Bool) (q : Fin 128) :
    FP.add .ieeeValue (innerWord candidate q) zero32=innerWord candidate q := by
  unfold innerWord
  split <;> decide +kernel

theorem weighted_sum (candidate : Bool) (q : Fin 128) :
    (List.finRange 128).foldl
        (fun acc k=>FP.add .ieeeValue acc
          (FP.mul .ieeeValue (upstreamWord q k) (probability32 candidate q k))) zero32 =
      innerWord candidate q := by
  rw [List.finRange_succ,List.foldl_cons,initial_term]
  apply fold_fixed
  intro k member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  have no : j.succ.val≠0 := by simp
  rw [weighted_zero candidate q j.succ (fun h=>no h.2),accumulator_fixed]

def scoreGradWord (candidate : Bool) (q k : Fin 128) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.sub .ieeeValue (upstreamWord q k) (innerWord candidate q))
    (probability32 candidate q k)

theorem first_key_gradient (candidate : Bool) (q : Fin 128) :
    scoreGradWord candidate q 0 =
      if candidate=Bool.false ∧ q.val=1 then quarter else zero32 := by
  by_cases active : q.val=1
  · have hq : q=(1 : Fin 128) := Fin.ext active
    subst q
    cases candidate <;> decide +kernel
  · simp only [scoreGradWord,upstreamWord,innerWord,active,false_and,and_false,if_false]
    rw [show FP.sub .ieeeValue zero32 zero32=zero32 by decide +kernel]
    exact zero_gradient candidate q 0

def oldScaledColumn (q : Fin 128) : FP.Value .bf16 :=
  FP.mul .ieeeValue
    (FP.cast .bf16 .ieeeValue (if q.val=1 then quarter else zero32))
    (FP.cast .bf16 .ieeeValue (scaleWord Bool.true))

def oldDotWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x40140000

theorem old_dot : wordDot 128 (fun _=>qUniform) oldScaledColumn=oldDotWord := by decide +kernel

theorem output_difference :
    FP.cast .bf16 .ieeeValue oldDotWord ≠ FP.Value.zero .bf16 := by decide +kernel

#axiomsClean multiply_zero
#axiomsClean weighted_sum
#axiomsClean first_key_gradient
#axiomsClean old_dot
#axiomsClean output_difference
end KeyGradient
end
end VeriTile.Triton.FP.BaddbmmMask
