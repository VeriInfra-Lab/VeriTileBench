import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Words
import VeriTile.Triton.Float.CountConversionExact

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

abbrev large16 := FP.Value.ofBits .bf16 0x7b00
abbrev large32 := FP.Value.ofBits .fp32 0x7b000000
abbrev chunkTotal := FP.Value.ofBits .fp32 0x7f000000
abbrev negInf32 := FP.Value.infinity .fp32 Bool.true
abbrev posInf32 := FP.Value.infinity .fp32
abbrev eps32 := FP.Value.ofBits .fp32 0x358637bd
abbrev invEpsilon := FP.Value.ofBits .fp32 0x447a0000
abbrev positiveOutput := FP.Value.zero .bf16
abbrev nanOutput := FP.Value.qNaN .bf16

def fromNatWord (n : Nat) : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (n : Rat)

/-- Exact IEEE word operations on both complete source executions. The only
reciprocal square roots reached are at positive infinity and at the rounded
epsilon. The finite result is certified by its rounding midpoints below. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with
    fromNat := fun _ n => value32 (fromNatWord n)
    literal := fun p d x =>
      if x=2048 then value32 (fromNatWord 2048)
      else if x=256 then value32 (fromNatWord 256)
      else if x=(0.000001 : ℝ) then value32 eps32
      else base.literal p d x
    unary := fun p op a => match op with
      | .rsqrt =>
        if a.2=posInf32 then value32 zero32
        else if a.2=eps32 then value32 invEpsilon
        else base.unary p op a
      | _ => base.unary p op a}

theorem cast_large : FP.cast .fp32 .ieeeValue large16=large32 := by decide +kernel
theorem eps_literal_rounded : FP.round .fp32 .ieeeValue (1/1000000 : Rat)=eps32 := by decide +kernel
theorem eps_rational : eps32.toRat?=some (8796093/8796093022208) := by decide +kernel
theorem inv_eps_rational : invEpsilon.toRat?=some 1000 := by decide +kernel
theorem inv_eps_rounding :
    (32767999/32768:ℝ) < 1/Real.sqrt (8796093/8796093022208) ∧
      1/Real.sqrt (8796093/8796093022208) < (32768001/32768:ℝ) := by
  apply FP.ChunkedReduction.sqrt_midpoints <;> norm_num

def addLarge (a : FP.Value .fp32) (_ : Nat) := FP.add .ieeeValue a large32

theorem chunk_sum :
    (List.finRange 256).foldl (fun a _=>FP.add .ieeeValue a large32) zero32=chunkTotal := by
  change (List.finRange 256).foldl (fun a i=>addLarge a i.val) zero32=chunkTotal
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val
    256 addLarge zero32]
  decide +kernel

theorem full_sum :
    (List.finRange 2048).foldl (fun a _=>FP.add .ieeeValue a large32) zero32=posInf32 := by
  let foldShape:=VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val (α:=FP.Value .fp32)
  let split:=VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append (α:=FP.Value .fp32)
  change (List.finRange 2048).foldl (fun a i=>addLarge a i.val) zero32=posInf32
  rw [foldShape 2048 addLarge zero32]
  change (List.range' 0 (512+1536)).foldl addLarge zero32=posInf32
  rw [split 0 512 1536]
  have fits : (List.range' 0 256).foldl addLarge zero32=chunkTotal := by decide +kernel
  have overflows : (List.range' 256 256).foldl addLarge chunkTotal=posInf32 := by decide +kernel
  have half : (List.range' 0 512).foldl addLarge zero32=posInf32 := by
    rw [split 0 256 256, fits]
    exact overflows
  rw [half]
  apply fold_fixed
  intro _ _
  change FP.add .ieeeValue posInf32 large32=posInf32
  decide +kernel

theorem sum_zero (n : Nat) :
    (List.finRange n).foldl (fun a _=>FP.add .ieeeValue a zero32) zero32=zero32 := by
  apply fold_fixed
  intro _ _
  decide +kernel

theorem sum_inf (n : Nat) :
    (List.finRange (n+1)).foldl (fun a _=>FP.add .ieeeValue a posInf32) zero32=posInf32 := by
  rw [List.finRange_succ,List.foldl_cons]
  have first : FP.add .ieeeValue zero32 posInf32=posInf32 := by decide +kernel
  rw [first]
  apply fold_fixed
  intro _ _
  decide +kernel

theorem averaged_chunk : FP.div .ieeeValue chunkTotal (fromNatWord 256)=large32 := by decide +kernel
theorem centered_chunk : FP.sub .ieeeValue large32 large32=zero32 := by decide +kernel
theorem original_mean :
    FP.div .ieeeValue posInf32 (fromNatWord 2048)=posInf32 := by decide +kernel
theorem original_centered : FP.sub .ieeeValue large32 posInf32=negInf32 := by decide +kernel
theorem original_square : FP.mul .ieeeValue negInf32 negInf32=posInf32 := by decide +kernel
theorem original_variance : FP.add .ieeeValue posInf32 eps32=posInf32 := by decide +kernel
theorem candidate_variance : FP.add .ieeeValue zero32 eps32=eps32 := by decide +kernel
theorem original_normalized : FP.mul .ieeeValue negInf32 zero32=nan32 := by decide +kernel
theorem candidate_normalized : FP.mul .ieeeValue zero32 invEpsilon=zero32 := by decide +kernel
theorem original_result :
    FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (FP.mul .ieeeValue one32 nan32) zero32)=nanOutput := by decide +kernel
theorem candidate_result :
    FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (FP.mul .ieeeValue one32 zero32) zero32)=positiveOutput := by decide +kernel

#axiomsClean inv_eps_rounding
#axiomsClean full_sum
#axiomsClean original_result
#axiomsClean candidate_result
end
end VeriTile.Triton.FP.LayerNormWelford
