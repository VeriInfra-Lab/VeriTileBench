import bench.bug_detection.tasks.attn_no_max_sub_fp16.Proofs.FP.GenericFrames
import bench.bug_detection.tasks.attn_no_max_sub_fp16.Proofs.FP.WitnessValues

namespace VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph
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
  refine ⟨?_, ?_⟩
  · intro p m k n a b
    exact VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.dot_supported rest p a b
  · exact half_supported rest

theorem original_instance : VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.Kernels.original =
    Generic.source Bool.false 16 64 128 := by rfl
theorem candidate_instance : VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.Kernels.candidate =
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
    Generic.scale (model rest) (dotOracle rest) (dot_support rest) = value32 scaleWord :=
  scale_exact rest

def scaledWord (x : FP.Value .fp32) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue x)) scaleWord

theorem scale_raw_dot : scaledWord rawDot32 = largeScore := by decide +kernel
theorem scale_zero : scaledWord zero32 = zero32 := by decide +kernel
theorem large_add_zero : FP.add .ieeeValue largeScore zero32 = largeScore := by decide +kernel
theorem zero_add_inf : FP.add .ieeeValue zero32 inf32 = inf32 := by decide +kernel

theorem scale_values (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .mul
      ((model rest).cast (some .fp32) .bf16 .real
        ((model rest).cast none .fp32 .bf16 (value32 x))) (value32 scaleWord) =
      value32 (scaledWord x) := rfl

theorem scores_at (rest : Algebra Carrier) (fill : Bool) (j : Fin 64) :
    Generic.scores (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),j,PUnit.unit) = value32 (scoreWord j) := by
  have graph := qk_dot rest j
  simp only [Generic.scores, Generic.dotValues, graph, scale_same, scale_values]
  have literal : (model rest).literal (some .fp32) .real 0 = value32 zero32 :=
    literal_zero rest (some .fp32)
  change (if fill then
      (model rest).binary (some .fp32) .real .add (value32 (scaledWord (dotWord j)))
        (if 0 < j.val then value32 inf32 else (model rest).literal (some .fp32) .real 0)
    else (model rest).cast (some .fp32) .real .real
      ((model rest).binary (some .fp32) .real .add (value32 (scaledWord (dotWord j)))
        (if 0 < j.val then value32 inf32 else (model rest).literal (some .fp32) .real 0))) =
      value32 (scoreWord j)
  rw [literal]
  by_cases first : j.val=0
  · have unmasked : ¬ 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, unmasked, ↓reduceIte, scale_raw_dot]
    cases fill <;> exact congrArg value32 large_add_zero
  · have masked : 0 < j.val := by omega
    simp only [dotWord, scoreWord, first, masked, ↓reduceIte, scale_zero]
    cases fill <;> exact congrArg value32 zero_add_inf

#axiomsClean dot_support
#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean qk_dot
#axiomsClean scale_same
#axiomsClean scale_raw_dot
#axiomsClean scale_zero
#axiomsClean large_add_zero
#axiomsClean zero_add_inf
#axiomsClean scale_values
#axiomsClean scores_at
end
end VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph
