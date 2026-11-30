import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OverflowRow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity nan32)

open local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section

def witnessHead (query active : Bool) : FP.Value .bf16 :=
  if active then (if query then one16 else positiveInf16) else plus16

def witnessHead32 (query active : Bool) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (witnessHead query active)

def overflowLogit (i : Nat) : FP.Value .fp32 :=
  if causalOff i then negativeInfinity else positiveInfinity

def overflowProbability (_ : Fin 128) : FP.Value .fp32 := nan32

def overflowWeight (_ : Fin 128) : FP.Value .bf16 := nan16

theorem overflow_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n]) (i : TileIndex [m,n])
    (query : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store32 (witnessHead32 Bool.true (decide (l.val = 0))))
    (key : ∀ l : Fin k, right (l,i.2.1,PUnit.unit) = store32 (witnessHead32 Bool.false (decide (l.val = 0)))) :
    Cell.mk .real ((model rest).cast (some .fp32) .real .real
      (values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i)) = fp positiveInfinity := by
  have blank : FP.cast .fp32 .ieeeValue plus16 =
      VeriTile.Triton.FP.PermuteProbabilityPair.zero32 := by decide +kernel
  have known : values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 positiveInfinity := by
    apply FPWitness.reference_score rest positive
    · simpa [witnessHead32, witnessHead] using query ⟨0,positive⟩
    · simpa [witnessHead32, witnessHead] using key ⟨0,positive⟩
    · intro l off
      simpa [off, witnessHead32, witnessHead, blank] using query l
    · intro l off
      simpa [off, witnessHead32, witnessHead, blank] using key l
  rw [known]
  rfl

#axiomsClean overflow_score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
