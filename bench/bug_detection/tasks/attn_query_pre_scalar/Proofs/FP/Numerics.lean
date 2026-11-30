import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.Certificates
import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.GenericReadback
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def base112 := FP.Value.ofBits .fp32 0x42e00000
def minusHalf := FP.Value.ofBits .fp32 0xbf000000
def scaleWord (useCandidateScale : Bool) := if useCandidateScale then scale128 else scale112
def expWord (useCandidateScale : Bool) := if useCandidateScale then exp128 else exp112
def stableWord (useCandidateScale : Bool) := if useCandidateScale then stabilized128 else stabilized112

/-- Extend the ordered BF16/FP32 software model only at the additional
power and exponential inputs certified by the witness. -/
def profile (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with
    literal := fun p d a => if a=112 then value32 base112 else base.literal p d a
    binary := fun p d op a b =>
      if op=.pow ∧ a.2=base112 ∧ b.2=minusHalf then value32 scale112
      else base.binary p d op a b
    unary := fun p op a =>
      if op=.exp ∧ a.2=stabilized112 then value32 exp112
      else if op=.exp ∧ a.2=stabilized128 then value32 exp128
      else base.unary p op a}

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b => VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (dotScalar rest) .bf16 .bf16 [] a b

theorem dot_support (rest : Algebra Carrier) :
    Generic.DotSupport (profile rest) (dotOracle rest) := by
  intro p m k n a b
  exact VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.dot_supported rest p a b

theorem value32_second (a : FP.Value .fp32) : (value32 a).2 = a := rfl

theorem scale_at (rest : Algebra Carrier) (useCandidateScale : Bool) :
    Generic.scale (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale =
      value32 (scaleWord useCandidateScale) := by
  cases useCandidateScale
  · have exponent : (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal (some .fp32) .real (-1/2) =
        value32 minusHalf := by
      norm_num [VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model, VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.base,
        VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
        VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
        VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
        VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
      rfl
    simp only [Generic.scale,profile,scaleWord,Bool.false_eq_true,↓reduceIte,if_pos rfl,
      show (-1/2 : ℝ) ≠ 112 by norm_num, exponent, value32_second, and_self]
    rfl
  · have base : (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal (some .fp32) .real 128 =
        value32 (FP.Value.ofBits .fp32 0x43000000) := by
      norm_num [VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model, VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.base,
        VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.model,
        VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
        VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
        VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
    have distinct : FP.Value.ofBits .fp32 0x43000000 ≠ base112 := by decide +kernel
    simp only [Generic.scale,profile,scaleWord,↓reduceIte,
      show (128 : ℝ) ≠ 112 by norm_num,show (-1/2 : ℝ) ≠ 112 by norm_num,base,
      value32_second, distinct, false_and, and_false]
    have reference := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale_exact rest
    change (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).cast (some .fp32) .real .real
      ((VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).binary (some .fp32) .real .pow
        (value32 (FP.Value.ofBits .fp32 0x43000000))
        ((VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal (some .fp32) .real (-1/2))) = value32 scale128
    simpa only [VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale,base] using reference

def scoreWord (useCandidateScale : Bool) (j : Fin 16) : FP.Value .fp32 :=
  if j.val=0 then zero32 else if j.val=1 then scaleWord useCandidateScale else inf32

def weightExp (useCandidateScale : Bool) (j : Fin 16) : FP.Value .fp32 :=
  if j.val=0 then expWord useCandidateScale else if j.val=1 then one32 else zero32

def totalWord (useCandidateScale : Bool) : FP.Value .fp32 := FP.add .ieeeValue (expWord useCandidateScale) one32

def pWord (useCandidateScale : Bool) (j : Fin 16) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (weightExp useCandidateScale j) (totalWord useCandidateScale))

def valueWord (j : Fin 16) : FP.Value .bf16 := if j.val=0 then one16 else zero16

def resultWord (useCandidateScale : Bool) : FP.Value .bf16 :=
  FP.Value.ofBits .bf16 (if useCandidateScale then 0x3ef5 else 0x3ef4)

theorem maximum_score (useCandidateScale : Bool) :
    (List.finRange 16).foldl (fun best j => FP.MaximumExact.maximumValue best (scoreWord useCandidateScale j)) inf32 =
      scaleWord useCandidateScale := by
  cases useCandidateScale <;> decide +kernel

theorem exp_total (useCandidateScale : Bool) :
    (List.finRange 16).foldl (fun acc j => FP.add .ieeeValue acc (weightExp useCandidateScale j)) zero32 =
      totalWord useCandidateScale := by
  cases useCandidateScale <;> decide +kernel

theorem result_bits (useCandidateScale : Bool) :
    FP.cast .bf16 .ieeeValue (wordDot 16 (pWord useCandidateScale) valueWord) = resultWord useCandidateScale := by
  cases useCandidateScale <;> decide +kernel

theorem stabilize_words (useCandidateScale : Bool) (j : Fin 16) :
    FP.sub .ieeeValue (scoreWord useCandidateScale j) (scaleWord useCandidateScale) =
      if j.val=0 then stableWord useCandidateScale else if j.val=1 then zero32 else inf32 := by
  cases useCandidateScale <;> by_cases first : j.val=0 <;> by_cases second : j.val=1 <;>
    simp only [scoreWord,scaleWord,stableWord,first,second,Bool.false_eq_true,↓reduceIte] <;>
    decide +kernel

theorem exp_at_word (rest : Algebra Carrier) (useCandidateScale : Bool) (j : Fin 16) :
    (profile rest).unary (some .fp32) .exp
        (value32 (if j.val=0 then stableWord useCandidateScale else if j.val=1 then zero32 else inf32)) =
      value32 (weightExp useCandidateScale j) := by
  have a : zero32 ≠ stabilized112 := by decide +kernel
  have b : zero32 ≠ stabilized128 := by decide +kernel
  have c : inf32 ≠ stabilized112 := by decide +kernel
  have d : inf32 ≠ stabilized128 := by decide +kernel
  have e : stabilized128 ≠ stabilized112 := by decide +kernel
  cases useCandidateScale <;> by_cases first : j.val=0 <;> by_cases second : j.val=1 <;>
    simp only [profile,stableWord,weightExp,expWord,first,second,Bool.false_eq_true,↓reduceIte,
      value32_second, a,b,c,d,e,true_and,one_ne_zero,
      if_true]
  all_goals rw [VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.exp_value, value32_second]
  all_goals first | rw [exp_zero] | rw [exp_inf]

#axiomsClean dot_support
#axiomsClean scale_at
#axiomsClean maximum_score
#axiomsClean exp_total
#axiomsClean result_bits
#axiomsClean stabilize_words
#axiomsClean exp_at_word
end
end VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
