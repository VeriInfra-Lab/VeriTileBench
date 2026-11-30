import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CausalRow

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 9000000

def queryLane (i : Nat) : FP.Value .bf16 :=
  if i=0 then FP.Value.ofBits .bf16 0x5f80
  else if i=1 then FP.Value.ofBits .bf16 0x5d00
  else plus16

def keyLane (i : Nat) : FP.Value .bf16 :=
  if i=0 then FP.Value.ofBits .bf16 0x5f7f
  else if i=1 then FP.Value.ofBits .bf16 0x5d80
  else plus16

def midpoint : FP.Value .fp32 := FP.Value.ofBits .fp32 0x7f7f8000

def firstProduct : FP.Value .fp32 := FP.Value.ofBits .fp32 0x7f7f0000

def candidateLogit : FP.Value .fp32 := FP.mul .ieeeValue midpoint scale32

def denominator : FP.Value .fp32 := FP.Value.ofBits .fp32 0x43800000

def candidateProbability : FP.Value .fp32 := FP.div .ieeeValue one32 denominator

def referenceNan : FP.Value .bf16 := FP.cast .bf16 .ieeeValue nan32

def finiteWeight : FP.Value .bf16 := FP.cast .bf16 .ieeeValue candidateProbability

def laneProduct (i : Nat) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (queryLane i)) (FP.cast .fp32 .ieeeValue (keyLane i))

theorem dot_prefix : FP.add .ieeeValue zero32 (laneProduct 0)=firstProduct ∧
    FP.add .ieeeValue firstProduct (laneProduct 1)=midpoint := by decide +kernel

theorem midpoint_tail (i : Nat) (later : 2 ≤ i) : FP.add .ieeeValue midpoint (laneProduct i)=midpoint := by
  have nonzero : i≠0 := by omega
  have nonone : i≠1 := by omega
  simp only [laneProduct,queryLane,keyLane,nonzero,nonone,if_false]
  decide +kernel

attribute [local irreducible] laneProduct in
theorem dot_saturates_when_narrowed (n : Nat) :
    (List.finRange (n+2)).foldl (fun a j=>FP.add .ieeeValue a (laneProduct j.val)) zero32=midpoint := by
  rw [List.finRange_succ,List.foldl_cons,List.foldl_map]
  change List.foldl _ (FP.add .ieeeValue zero32 (laneProduct 0)) (List.finRange (n+1))=_
  rw [dot_prefix.1,List.finRange_succ,List.foldl_cons,List.foldl_map]
  change List.foldl _ (FP.add .ieeeValue firstProduct (laneProduct 1)) (List.finRange n)=_
  rw [dot_prefix.2]
  apply foldl_fixed
  intro j _
  exact midpoint_tail (j.val+1+1) (by omega)

theorem casts_and_scales :
    FP.cast .bf16 .ieeeValue midpoint=positiveInf16 ∧
    FP.mul .ieeeValue positiveInf16 scale16=positiveInf16 ∧
    FP.cast .fp32 .ieeeValue positiveInf16=positiveInfinity ∧
    FP.add .ieeeValue midpoint zero32=midpoint ∧
    FP.sub .ieeeValue candidateLogit candidateLogit=zero32 := by
  decide +kernel

theorem reference_row_words (rest : Algebra Word) (precision : Option ComputeDType) :
    maximum32 negativeInfinity positiveInfinity = positiveInfinity ∧
    maximum32 positiveInfinity positiveInfinity = positiveInfinity ∧
    unnormalized rest precision positiveInfinity positiveInfinity = store32 nan32 ∧
    FP.div .ieeeValue nan32 nan32 = nan32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  unfold unnormalized
  rw [probability_words.1]
  rfl

theorem candidate_row_words (rest : Algebra Word) (precision : Option ComputeDType) :
    maximum32 negativeInfinity candidateLogit = candidateLogit ∧
    maximum32 candidateLogit candidateLogit = candidateLogit ∧
    unnormalized rest precision candidateLogit candidateLogit = store32 one32 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  unfold unnormalized
  rw [casts_and_scales.2.2.2.2]
  rfl

theorem value_products :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue referenceNan)
      (FP.cast .fp32 .ieeeValue plus16)=nan32 ∧
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue finiteWeight)
      (FP.cast .fp32 .ieeeValue plus16)=zero32 := by
  decide +kernel

#axiomsClean dot_prefix
#axiomsClean midpoint_tail
#axiomsClean dot_saturates_when_narrowed
#axiomsClean casts_and_scales
#axiomsClean reference_row_words
#axiomsClean candidate_row_words
#axiomsClean value_products

end
end VeriTile.Triton.FP.FA4MLA.Decode
