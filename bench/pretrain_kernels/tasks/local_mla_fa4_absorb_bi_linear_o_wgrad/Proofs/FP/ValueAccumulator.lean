import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import VeriTile.Triton.Float.BitValueLaws

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueAccumulator

open VeriTile Triton
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open CausalProbability (countWord)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

def NonnegativeFinite (x : FP.Value .fp32) : Prop :=
  x.sign = Bool.false ∧ x.exponent ≠ 255

private def valid (x : FP.Value .fp32) : Bool :=
  decide (x.sign = Bool.false ∧ x.exponent ≠ 255)

private theorem decode_finite (x : FP.Value .fp32) (ok : NonnegativeFinite x) :
    ∃ magnitude, x.decode = .finite Bool.false magnitude := by
  have exponent : (x.exponent == 255) = Bool.false := by simp [ok.2]
  unfold FP.Value.decode
  simp only [exponent, Bool.false_eq_true, ↓reduceIte, ok.1]
  exact ⟨_,rfl⟩

private theorem add_zero (x : FP.Value .fp32) (ok : NonnegativeFinite x) :
    FP.add .ieeeValue x zero32 = x := by
  obtain ⟨magnitude,decoded⟩ := decode_finite x ok
  unfold FP.add
  rw [show FP.prepare .ieeeValue x = x from rfl, decoded,
    show (FP.prepare .ieeeValue zero32).decode = .finite Bool.false 0 by decide +kernel]
  change FP.round .fp32 .ieeeValue (magnitude + 0)
    (if (magnitude == 0) && (0 : Rat) == 0 && Bool.false == Bool.false then Bool.false else Bool.false) = x
  simpa using (FP.BitValueLaws.round_of_decode_finite x Bool.false magnitude decoded)

private def activeProduct (count : Nat) : FP.Value .fp32 :=
  let probability := FP.div .ieeeValue one32 (countWord count)
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue probability))
    (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent)

private def zeroProduct (count : Nat) : FP.Value .fp32 :=
  let probability := FP.div .ieeeValue zero32 (countWord count)
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue probability))
    (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent)

theorem zero_product (count : Fin 129) (nonempty : 0 < count.val) :
    zeroProduct count.val = zero32 := by
  have all : ∀ n : Fin 129, 0 < n.val → zeroProduct n.val = zero32 := by decide +kernel
  exact all count nonempty

def zero_after_narrowing (word : FP.Value .fp32) : Prop :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue word))
    (FP.cast .fp32 .ieeeValue plus16) = zero32

private def traceValid (product : FP.Value .fp32) : Nat → FP.Value .fp32 → Bool
  | 0, x => valid x && decide (FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue x)) (FP.cast .fp32 .ieeeValue plus16) = zero32)
  | n+1, x => valid x && traceValid product n (FP.add .ieeeValue x product)

private theorem fold_valid {Lane : Type} (product : FP.Value .fp32) (lanes : List Lane)
    (live : Lane → Bool) (start : FP.Value .fp32)
    (checked : traceValid product (lanes.countP live) start = Bool.true) :
    zero_after_narrowing (lanes.foldl (fun acc lane =>
      FP.add .ieeeValue acc (if live lane then product else zero32)) start) := by
  induction lanes generalizing start with
  | nil =>
    simp only [List.countP_nil, traceValid, List.foldl_nil] at checked ⊢
    unfold zero_after_narrowing
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  | cons lane tail ih =>
    cases state : live lane
    · simp only [List.countP_cons, state, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at checked
      have initial : valid start = Bool.true := by
        cases h : tail.countP live with
        | zero =>
          rw [h,traceValid] at checked
          exact (Bool.and_eq_true_iff.mp checked).1
        | succ n =>
          have conjunct : (valid start && traceValid product n (FP.add .ieeeValue start product)) = Bool.true := by
            simpa only [h,traceValid] using checked
          exact (Bool.and_eq_true_iff.mp conjunct).1
      simp only [List.foldl_cons, state, Bool.false_eq_true, ↓reduceIte]
      have initialFinite : start.sign = Bool.false ∧ start.exponent ≠ 255 :=
        of_decide_eq_true initial
      rw [add_zero start initialFinite]
      exact ih start checked
    · simp only [List.countP_cons, state, ↓reduceIte, traceValid] at checked
      simp only [List.foldl_cons, state, ↓reduceIte]
      exact ih _ (Bool.and_eq_true_iff.mp checked).2

#axiomsClean fold_valid
#axiomsClean zero_product

private def countInBlock (block : Fin 16) (position : Fin 8) :=
  1 + block.val * 8 + position.val

private theorem checked_block (block : Fin 16) :
    ∀ position : Fin 8, traceValid (activeProduct (countInBlock block position))
      (countInBlock block position) zero32 = Bool.true := by
  fin_cases block <;> decide +kernel

private theorem checked_trace (count : Fin 129) (nonempty : 0 < count.val) :
    traceValid (activeProduct count.val) count.val zero32 = Bool.true := by
  have countFits := count.isLt
  let block : Fin 16 := ⟨(count.val-1)/8,by omega⟩
  let position : Fin 8 := ⟨(count.val-1)%8,by omega⟩
  have value : countInBlock block position = count.val := by
    dsimp only [countInBlock,block,position]
    omega
  simpa only [value] using checked_block block position

theorem value_sum {Lane : Type} (count : Fin 129) (nonempty : 0 < count.val) (lanes : List Lane)
    (live : Lane → Bool) (observed : lanes.countP live = count.val) :
    zero_after_narrowing (lanes.foldl (fun acc lane =>
      FP.add .ieeeValue acc (if live lane then activeProduct count.val else zeroProduct count.val)) zero32) := by
  rw [zero_product count nonempty]
  apply fold_valid
  rw [observed]
  exact checked_trace count nonempty

theorem probability_value_sum (query : Fin 128) :
    zero_after_narrowing ((List.finRange 128).foldl (fun acc lane =>
      FP.add .ieeeValue acc (FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (CausalProbability.probability query lane)))
        (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent))) zero32) := by
  let n : Fin 129 := ⟨CausalProbability.activeCount query,
    Nat.lt_succ_of_le (CausalProbability.active_count_le query)⟩
  have product (lane : Fin 128) :
      FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (CausalProbability.probability query lane)))
        (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) =
        (if decide (lane.val ≤ query.val) then activeProduct n.val else zeroProduct n.val) := by
    unfold CausalProbability.probability CausalProbability.weight activeProduct zeroProduct
    by_cases active : lane.val ≤ query.val
    · simp only [active, decide_true, ↓reduceIte, n]
    · simp only [active, decide_false, Bool.false_eq_true, ↓reduceIte, n]
  simp only [product]
  exact value_sum n (CausalProbability.active_count_pos query) (List.finRange 128)
    (fun lane => decide (lane.val ≤ query.val)) rfl

#axiomsClean value_sum
#axiomsClean probability_value_sum

end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueAccumulator
