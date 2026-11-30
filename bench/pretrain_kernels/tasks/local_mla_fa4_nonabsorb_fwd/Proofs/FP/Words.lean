import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles
import Mathlib.Data.Real.Sqrt

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity positiveInf16 nan32 mask16)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 17000000

def rawProjection : FP.Value .fp32 := FP.Value.ofBits .fp32 0x43b50000
def projectionScale : FP.Value .fp32 := FP.round .fp32 .ieeeValue (4419417382415922/100000000000000000 : Rat)
def one16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3f80
def sixteen16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4180
def sixteen32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x41800000
def square32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x43800000
def inverse16 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3d800000
def normEpsilon : FP.Value .fp32 := FP.round .fp32 .ieeeValue (1/1000000 : Rat)
def squareTotal : FP.Value .fp32 := FP.Value.ofBits .fp32 0x47800000
def gammaScale : FP.Value .fp32 := FP.round .fp32 .ieeeValue (1/10 : Rat)

def queryWord : FP.Value .bf16 := FP.Value.ofBits .bf16 0x5f81
def keyWord : FP.Value .bf16 := FP.Value.ofBits .bf16 0x5f7e
def rawQuery : FP.Value .fp32 := FP.Value.ofBits .fp32 0x61810000
def rawKey : FP.Value .fp32 := FP.Value.ofBits .fp32 0x617e0000
def scoreWord : FP.Value .fp32 := FP.Value.ofBits .fp32 0x7f7ffc00
def scoreScale : FP.Value .fp32 := FP.round .fp32 .ieeeValue (7216878364870322/100000000000000000 : Rat)
def scaledScore : FP.Value .fp32 := FP.mul .ieeeValue scoreWord scoreScale

theorem upstream_values :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue rawProjection projectionScale)=sixteen16 ∧
    FP.cast .fp32 .ieeeValue sixteen16=sixteen32 ∧
    FP.mul .ieeeValue sixteen32 sixteen32=square32 ∧
    FP.add .ieeeValue square32 normEpsilon=square32 ∧
    FP.mul .ieeeValue sixteen32 inverse16=one32 ∧
    FP.cast .bf16 .ieeeValue one32=one16 ∧
    FP.add .ieeeValue (FP.mul .ieeeValue zero32 gammaScale) one32=one32 ∧
    FP.div .ieeeValue squareTotal square32=square32 := by
  decide +kernel

theorem square_sum :
    (List.replicate 256 square32).foldl (FP.add .ieeeValue) zero32=squareTotal := by
  decide +kernel

theorem rsqrt_exact : (Real.sqrt (256 : ℝ))⁻¹=(1/16 : ℝ) := by
  have square : Real.sqrt ((16 : ℝ)^2)=16 := Real.sqrt_sq (by norm_num)
  rw [show (256 : ℝ)=(16 : ℝ)^2 by norm_num,square]
  norm_num

theorem head_values :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue rawQuery inverse16)=queryWord ∧
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue rawKey inverse16)=keyWord ∧
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord) (FP.cast .fp32 .ieeeValue keyWord)=scoreWord ∧
    FP.add .ieeeValue zero32 scoreWord=scoreWord ∧
    FP.add .ieeeValue scoreWord zero32=scoreWord ∧
    FP.cast .bf16 .ieeeValue scoreWord=positiveInf16 := by
  decide +kernel

theorem attention_scores :
    scaledScore.isNaN=Bool.false ∧ scaledScore.isInf=Bool.false ∧
    FP.mul .ieeeValue positiveInf16 (FP.cast .bf16 .ieeeValue scoreScale)=positiveInf16 ∧
    FP.add .ieeeValue positiveInf16 mask16=positiveInf16 ∧
    FP.add .ieeeValue positiveInf16 plus16=positiveInf16 ∧
    FP.sub .ieeeValue positiveInfinity positiveInfinity=nan32 ∧
    FP.sub .ieeeValue scaledScore scaledScore=zero32 ∧
    FP.sub .ieeeValue negativeInfinity scaledScore=negativeInfinity ∧
    FP.div .ieeeValue zero32 one32=zero32 ∧
    FP.div .ieeeValue one32 one32=one32 := by
  decide +kernel

#axiomsClean upstream_values
#axiomsClean square_sum
#axiomsClean rsqrt_exact
#axiomsClean head_values
#axiomsClean attention_scores
end
end VeriTile.Triton.FP.NonAbsorbWideScore
