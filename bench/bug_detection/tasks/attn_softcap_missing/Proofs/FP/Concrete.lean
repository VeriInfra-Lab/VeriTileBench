import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.GenericFrames
import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.WitnessValues

namespace VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b => VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (dotScalar rest) .bf16 .bf16 [] a b

theorem dot_support (rest : Algebra Carrier) : Generic.DotSupport (model rest) (dotOracle rest) := by
  intro p m k n a b
  exact dot_supported rest p a b

theorem original_instance : VeriTile.Bench.BugDetection.attn_softcap_missing.Kernels.original =
    Generic.source Bool.false 16 64 128 := by rfl
theorem candidate_instance : VeriTile.Bench.BugDetection.attn_softcap_missing.Kernels.candidate =
    Generic.source Bool.true 16 64 128 := by rfl

theorem qk_dot (rest : Algebra Carrier) (col : Fin 64) :
    dotOracle rest (Generic.qValues witnessState.mem 64 128 0) (Generic.kValues witnessState.mem 64 128 0)
      ((0 : Fin 64),col,PUnit.unit) = value32 (dotWord col) := by
  have left : ∀ k : Fin 128, Generic.qValues witnessState.mem 64 128 0 ((0 : Fin 64),k,PUnit.unit) =
      value16 (qWord k) := by
    intro k
    simpa only [Generic.qValues,Nat.zero_mul,Nat.zero_add] using q_at (0 : Fin 64) k
  have right : ∀ k : Fin 128, Generic.kValues witnessState.mem 64 128 0 (k,col,PUnit.unit) =
      value16 (kWord col k) := by
    intro k
    simpa only [Generic.kValues,Nat.zero_mul,Nat.zero_add] using key_at col k
  have ordered := ordered_words rest (Generic.qValues witnessState.mem 64 128 0) (Generic.kValues witnessState.mem 64 128 0)
    (0 : Fin 64) col qWord (kWord col) left right
  exact ordered.trans (congrArg value32 (qk_words col))

theorem scale_same (rest : Algebra Carrier) :
    Generic.scale (model rest) (dotOracle rest) (dot_support rest) = value32 scaleWord := by
  have eq : Generic.scale (model rest) (dotOracle rest) (dot_support rest) = VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale rest := by
    norm_num [Generic.scale, model, VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale]
  exact eq.trans (scale_exact rest)

theorem literal_zero_softcap (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real 0 = value32 zero32 := by
  simpa [model, show (0 : ℝ) ≠ 50 by norm_num] using literal_zero rest (some .fp32)

def scaledWord (x : FP.Value .fp32) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue x)) scaleWord

theorem scale_dot (j : Fin 64) : scaledWord (dotWord j) = dotWord j := by
  by_cases h : j.val=0 <;> simp only [dotWord,h,↓reduceIte] <;> decide +kernel

theorem scale_values (rest : Algebra Carrier) (j : Fin 64) :
    (model rest).binary (some .fp32) .real .mul
      ((model rest).cast (some .fp32) .bf16 .real
        ((model rest).cast none .fp32 .bf16 (value32 (dotWord j)))) (value32 scaleWord) =
      value32 (dotWord j) := by
  change value32 (scaledWord (dotWord j)) = _
  exact congrArg value32 (scale_dot j)

def capped (M : Algebra Carrier) (x : Carrier) : Carrier :=
  let cap := M.literal (some .fp32) .real 50
  M.binary (some .fp32) .real .mul cap
    (M.unary (some .fp32) .tanh (M.binary (some .fp32) .real .div x cap))

theorem infinity_div_cap : FP.div .ieeeValue plusInf32 capWord = plusInf32 := by decide +kernel
theorem zero_div_cap : FP.div .ieeeValue zero32 capWord = zero32 := by decide +kernel
theorem cap_mul_one : FP.mul .ieeeValue capWord one32 = capWord := by decide +kernel
theorem cap_mul_zero : FP.mul .ieeeValue capWord zero32 = zero32 := by decide +kernel
theorem cap_add_zero : FP.add .ieeeValue capWord zero32 = capWord := by decide +kernel
theorem infinity_add_zero : FP.add .ieeeValue plusInf32 zero32 = plusInf32 := by decide +kernel
theorem zero_add_inf : FP.add .ieeeValue zero32 inf32 = inf32 := by decide +kernel

theorem capped_positive_inf (rest : Algebra Carrier) :
    capped (model rest) (value32 plusInf32) = value32 capWord := by
  simp only [capped, literal_cap]
  have divWord : (model rest).binary (some .fp32) .real .div (value32 plusInf32) (value32 capWord) =
      value32 plusInf32 := congrArg value32 infinity_div_cap
  rw [divWord, tanh_positive_inf]
  exact congrArg value32 cap_mul_one

theorem capped_zero (rest : Algebra Carrier) :
    capped (model rest) (value32 zero32) = value32 zero32 := by
  simp only [capped, literal_cap]
  have divWord : (model rest).binary (some .fp32) .real .div (value32 zero32) (value32 capWord) =
      value32 zero32 := congrArg value32 zero_div_cap
  rw [divWord, tanh_positive_zero]
  exact congrArg value32 cap_mul_zero

theorem scores_zero (rest : Algebra Carrier) (fill : Bool) (j : Fin 64) :
    Generic.scores (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),j,PUnit.unit) = value32 (scoreWord fill j) := by
  have graph := qk_dot rest j
  simp only [Generic.scores, Generic.dotValues, graph, scale_same, scale_values]
  change (model rest).cast (some .fp32) .real .real
    ((model rest).binary (some .fp32) .real .add
      (if fill then value32 (dotWord j) else capped (model rest) (value32 (dotWord j)))
      (if 0 < j.val then value32 inf32 else (model rest).literal (some .fp32) .real 0)) =
    value32 (scoreWord fill j)
  rw [literal_zero_softcap]
  cases fill <;> by_cases first : j.val=0
  · have unmasked : ¬ 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, unmasked, Bool.false_eq_true, ↓reduceIte, capped_positive_inf]
    exact congrArg value32 cap_add_zero
  · have masked : 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, masked, Bool.false_eq_true, ↓reduceIte, capped_zero]
    exact congrArg value32 zero_add_inf
  · have unmasked : ¬ 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, unmasked, ↓reduceIte]
    exact congrArg value32 infinity_add_zero
  · have masked : 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, masked, ↓reduceIte]
    exact congrArg value32 zero_add_inf

#axiomsClean dot_support
#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean qk_dot
#axiomsClean scale_same
#axiomsClean literal_zero_softcap
#axiomsClean scale_dot
#axiomsClean scale_values
#axiomsClean infinity_div_cap
#axiomsClean zero_div_cap
#axiomsClean cap_mul_one
#axiomsClean cap_mul_zero
#axiomsClean cap_add_zero
#axiomsClean infinity_add_zero
#axiomsClean zero_add_inf
#axiomsClean capped_positive_inf
#axiomsClean capped_zero
#axiomsClean scores_zero
end
end VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
