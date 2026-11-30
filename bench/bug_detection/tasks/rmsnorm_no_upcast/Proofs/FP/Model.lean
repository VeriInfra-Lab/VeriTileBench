import bench.bug_detection.tasks.rmsnorm_no_upcast.Proofs.FP.Source
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Model

namespace VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (x16 x32 square width32 eps32 weight32)
open VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph (reduceIndex)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000

def square16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4680
def saturatedSum : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4a80
def saturated32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x4a800000
def variance16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4500
def inverse32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3cb504f3
def inverse16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3cb5
def normalized16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4035
def weight16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4980
def output16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4a35

def bf16Sum {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (values : Values Carrier .bf16 shape) :
    Values Carrier .bf16 (TileShape.reduceShape shape ax keep) :=
  fun i => value16 ((List.finRange (TileShape.axisDim shape ax)).foldl
    (fun acc k => FP.add .ieeeValue acc (values (reduceIndex ax keep i k)).1) zero16)

/-- On the witness, the low-precision reduction reaches 2048 before
reciprocal square root. The retained operation uses its nearest FP32 word. -/
def baseRest (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with
    unary := fun p op a => match op with
      | .rsqrt => if a.2=width32 then value32 inverse32 else rest.unary p op a
      | _ => rest.unary p op a
    reduceSumTyped := fun p d {shape} ax keep =>
      match d with
      | .bf16 => fun a => some (bf16Sum ax keep a)
      | d => fun a => rest.reduceSumTyped p d ax keep a}

def model (rest : Algebra Carrier) : Algebra Carrier := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model (baseRest rest)

theorem inverse_root_bounds :
    ((inverse32.toRat?.getD 0)-1/(2^30 : Rat))^2 < 1/2048 ∧
    (1/2048 : Rat) < ((inverse32.toRat?.getD 0)+1/(2^30 : Rat))^2 := by
  decide +kernel

theorem bf16_sum_supported (rest : Algebra Carrier) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (a : Values Carrier .bf16 shape) :
    (model rest).reduceSumTyped p .bf16 ax keep a = some (bf16Sum ax keep a) := rfl

theorem inverse_word (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .rsqrt (value32 width32) = value32 inverse32 := by
  have distinct : width32 ≠ square := by decide +kernel
  have projection : (value32 width32).2 = width32 := rfl
  change (if (value32 width32).2 = square then value32 VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.invRMS
    else if (value32 width32).2 = width32 then value32 inverse32
    else rest.unary (some .fp32) .rsqrt (value32 width32)) = _
  simp only [projection, distinct, ↓reduceIte]

theorem squares_bf16 : FP.mul .ieeeValue x16 x16 = square16 := by decide +kernel
theorem saturated_fold :
    (List.finRange 2048).foldl (fun acc _ => FP.add .ieeeValue acc square16) zero16 = saturatedSum := by
  let sumSquare := fun (carry : FP.Value .bf16) (_ : Nat) => FP.add .ieeeValue carry square16
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 2048 sumSquare zero16,
    VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 256 1792]
  have peak : (List.range' 0 256).foldl sumSquare zero16 = saturatedSum := by decide +kernel
  rw [peak]
  have stable (col : Nat) : sumSquare saturatedSum col = saturatedSum := by
    change FP.add .ieeeValue saturatedSum square16 = saturatedSum
    decide +kernel
  generalize (List.range' (0+256) 1792) = remainder
  induction remainder with
  | nil => rfl
  | cons col tail ih => simpa only [List.foldl_cons, stable] using ih

theorem saturated_widen : FP.cast .fp32 .ieeeValue saturatedSum = saturated32 := by decide +kernel
theorem variance_divide : FP.div .ieeeValue saturated32 width32 = width32 := by decide +kernel
theorem variance_narrow : FP.cast .bf16 .ieeeValue width32 = variance16 := by decide +kernel
theorem variance_add_eps : FP.add .ieeeValue variance16 (FP.cast .bf16 .ieeeValue eps32) = variance16 := by decide +kernel
theorem variance_widen : FP.cast .fp32 .ieeeValue variance16 = width32 := by decide +kernel
theorem inverse_narrow : FP.cast .bf16 .ieeeValue inverse32 = inverse16 := by decide +kernel
theorem normalized_word : FP.mul .ieeeValue x16 inverse16 = normalized16 := by decide +kernel
theorem weight_narrow : FP.cast .bf16 .ieeeValue weight32 = weight16 := by decide +kernel
theorem result_word : FP.mul .ieeeValue weight16 normalized16 = output16 := by decide +kernel

#axiomsClean inverse_root_bounds
#axiomsClean bf16_sum_supported
#axiomsClean inverse_word
#axiomsClean squares_bf16
#axiomsClean saturated_fold
#axiomsClean saturated_widen
#axiomsClean variance_divide
#axiomsClean variance_narrow
#axiomsClean variance_add_eps
#axiomsClean variance_widen
#axiomsClean inverse_narrow
#axiomsClean normalized_word
#axiomsClean weight_narrow
#axiomsClean result_word
end
end VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
