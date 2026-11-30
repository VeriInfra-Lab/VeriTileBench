import bench.bug_detection.tasks.ben_rms_div_vs_rsqrt.Proofs.FP.Source
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Model

namespace VeriTile.Bench.BugDetection.ben_rms_div_vs_rsqrt.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (width32 eps32)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

def sampleWord (col : Nat) : FP.Value .bf16 :=
  if col=0 then FP.Value.ofBits .bf16 0x43a0
  else if col<3 then FP.Value.ofBits .bf16 0x4280
  else FP.Value.ofBits .bf16 0x4340

def firstF32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x43a00000
def rootWord : FP.Value .fp32 := FP.round .fp32 .ieeeValue 192
def reciprocalWord : FP.Value .fp32 := FP.round .fp32 .ieeeValue (1/192)
def varianceWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x47100000
def totalWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x4c900000
def weightWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f1b6666

def normalizedWord (candidate : Bool) : FP.Value .fp32 :=
  if candidate then FP.Value.ofBits .fp32 0x3fd55555 else FP.Value.ofBits .fp32 0x3fd55556
def expected (candidate : Bool) : FP.Value .bf16 :=
  if candidate then FP.Value.ofBits .bf16 0x3f81 else FP.Value.ofBits .bf16 0x3f82

/-- Both special cases are the nearest-even roundings of the respective real
functions on the encountered variance. Other operands retain the base model. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model rest
  {base with unary := fun p op a =>
    match op with
    | .sqrt => if a.2=varianceWord then value32 rootWord else base.unary p op a
    | .rsqrt => if a.2=varianceWord then value32 reciprocalWord else base.unary p op a
    | _ => base.unary p op a }

theorem variance_rational : varianceWord.toRat? = some 36864 := by decide +kernel
theorem square_root_real : Real.sqrt 36864 = 192 := by
  rw [show (36864 : ℝ) = 192^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 192)]

theorem root_word (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .sqrt (value32 varianceWord) = value32 rootWord := by
  change (if varianceWord=varianceWord then value32 rootWord
    else (VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model rest).unary (some .fp32) .sqrt (value32 varianceWord)) = _
  rw [if_pos rfl]

theorem reciprocal_word (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .rsqrt (value32 varianceWord) = value32 reciprocalWord := by
  change (if varianceWord=varianceWord then value32 reciprocalWord
    else (VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model rest).unary (some .fp32) .rsqrt (value32 varianceWord)) = _
  rw [if_pos rfl]

def squareAtColumn (col : Nat) : FP.Value .fp32 :=
  let f := FP.cast .fp32 .ieeeValue (sampleWord col)
  FP.mul .ieeeValue f f

theorem sum_of_squares :
    (List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (squareAtColumn j.val)) zero32 =
      totalWord := by
  let step := (fun carry (col : Nat) => FP.add .ieeeValue carry (squareAtColumn col))
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 2048 step zero32]
  change (List.range' 0 2048).foldl step zero32 = totalWord
  have prefix256 : (List.range' 0 256).foldl step zero32 = (FP.Value.ofBits .fp32 0x4b100000) := by
    decide +kernel
  have prefix512 : (List.range' 0 512).foldl step zero32 = (FP.Value.ofBits .fp32 0x4b900000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 256 256, prefix256]
    change (List.range' 256 256).foldl step (FP.Value.ofBits .fp32 0x4b100000) = (FP.Value.ofBits .fp32 0x4b900000)
    decide +kernel
  have prefix768 : (List.range' 0 768).foldl step zero32 = (FP.Value.ofBits .fp32 0x4bd80000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 512 256, prefix512]
    change (List.range' 512 256).foldl step (FP.Value.ofBits .fp32 0x4b900000) = (FP.Value.ofBits .fp32 0x4bd80000)
    decide +kernel
  have prefix1024 : (List.range' 0 1024).foldl step zero32 = (FP.Value.ofBits .fp32 0x4c100000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 768 256, prefix768]
    change (List.range' 768 256).foldl step (FP.Value.ofBits .fp32 0x4bd80000) = (FP.Value.ofBits .fp32 0x4c100000)
    decide +kernel
  have prefix1280 : (List.range' 0 1280).foldl step zero32 = (FP.Value.ofBits .fp32 0x4c340000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1024 256, prefix1024]
    change (List.range' 1024 256).foldl step (FP.Value.ofBits .fp32 0x4c100000) = (FP.Value.ofBits .fp32 0x4c340000)
    decide +kernel
  have prefix1536 : (List.range' 0 1536).foldl step zero32 = (FP.Value.ofBits .fp32 0x4c580000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1280 256, prefix1280]
    change (List.range' 1280 256).foldl step (FP.Value.ofBits .fp32 0x4c340000) = (FP.Value.ofBits .fp32 0x4c580000)
    decide +kernel
  have prefix1792 : (List.range' 0 1792).foldl step zero32 = (FP.Value.ofBits .fp32 0x4c7c0000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1536 256, prefix1536]
    change (List.range' 1536 256).foldl step (FP.Value.ofBits .fp32 0x4c580000) = (FP.Value.ofBits .fp32 0x4c7c0000)
    decide +kernel
  have prefix2048 : (List.range' 0 2048).foldl step zero32 = totalWord := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1792 256, prefix1792]
    change (List.range' 1792 256).foldl step (FP.Value.ofBits .fp32 0x4c7c0000) = totalWord
    decide +kernel
  exact prefix2048

#axiomsClean sum_of_squares

theorem input_cast : FP.cast .fp32 .ieeeValue (sampleWord 0) = firstF32 := by decide +kernel
theorem divide_width : FP.div .ieeeValue totalWord width32 = varianceWord := by decide +kernel
theorem add_eps : FP.add .ieeeValue varianceWord eps32 = varianceWord := by decide +kernel
theorem original_norm : FP.mul .ieeeValue firstF32 reciprocalWord = normalizedWord Bool.false := by decide +kernel
theorem candidate_norm : FP.div .ieeeValue firstF32 rootWord = normalizedWord Bool.true := by decide +kernel
theorem final_round (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue weightWord (normalizedWord candidate)) = expected candidate := by
  cases candidate <;> decide +kernel

