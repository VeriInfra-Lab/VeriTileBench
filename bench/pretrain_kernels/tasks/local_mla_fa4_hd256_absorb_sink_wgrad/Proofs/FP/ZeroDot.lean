import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (arithmetic model bf headLane32 headLane sparse_dot_bf16 sparse_dot_fp32 zero_ones nan_propagation)
open local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 1500000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem add_zero : FP.add .ieeeValue zero32 zero32 = zero32 := by decide +kernel

theorem fp32 {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m, k]) (right : Values Word .real [k, n]) (i : TileIndex [m, n])
    (terms : ∀ lane : Fin k,
      FP.mul .ieeeValue (left (i.1, lane, PUnit.unit)).f32 (right (lane, i.2.1, PUnit.unit)).f32 =
        zero32) : values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 zero32 :=
  sparse_dot_fp32 rest positive left right i zero32 (terms _) (fun lane _ => terms lane) add_zero add_zero

theorem bf16 {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m, k]) (right : Values Word .bf16 [k, n]) (i : TileIndex [m, n])
    (terms : ∀ lane : Fin k,
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1, lane, PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (right (lane, i.2.1, PUnit.unit)).bf) = zero32) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf plus16 := by
  rw [sparse_dot_bf16 rest positive left right i zero32
    (terms _) (fun lane _ => terms lane) add_zero add_zero]
  exact congrArg bf nan_propagation.2.2.2.2.2

theorem zero_mul_head (query lane : Bool) :
    FP.mul .ieeeValue zero32 (headLane32 query lane) = zero32 := by
  cases query <;> cases lane <;> decide +kernel

theorem head_mul_zero (query lane : Bool) :
    FP.mul .ieeeValue (headLane32 query lane) zero32 = zero32 := by
  cases query <;> cases lane <;> decide +kernel

theorem weight_mul_zero (active : Bool) :
    FP.mul .ieeeValue (if active then one32 else zero32) zero32 = zero32 := by
  cases active <;> decide +kernel

theorem zero_bf16_terms :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16) (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  decide +kernel

#axiomsClean fp32
#axiomsClean bf16
#axiomsClean zero_mul_head
#axiomsClean head_mul_zero
#axiomsClean weight_mul_zero
#axiomsClean zero_bf16_terms
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot
