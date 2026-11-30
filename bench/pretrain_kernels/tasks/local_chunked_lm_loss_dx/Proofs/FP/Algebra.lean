import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles
import VeriTile.Triton.Float.ScalarOpsLaws
import VeriTile.Triton.Float.CastExact.Idempotence

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

theorem one_preserves_widened (x : FP.Value .bf16) :
    FP.mul .ieeeValue one32 (FP.cast .fp32 .ieeeValue x) = FP.cast .fp32 .ieeeValue x := by
  change FP.mul .ieeeValue (FP.ScalarOpsLaws.one .fp32) (FP.cast .fp32 .ieeeValue x) = _
  rw [FP.ScalarOpsLaws.one_mul_cast, FP.CastExact.cast_idempotent]

theorem source_upstream (rest : Algebra Word) (x : Word) :
    (model rest).binary (some .fp32) .real .mul
      ((model rest).literal (some .fp32) .real 1.0)
      ((model rest).cast (some .fp32) .bf16 .real x) =
      (model rest).cast (some .fp32) .bf16 .real x := by
  rw [show (1.0 : ℝ)=1 by norm_num, one_literal]
  change store32 (FP.mul .ieeeValue one32 (FP.cast .fp32 .ieeeValue x.bf)) =
    store32 (FP.cast .fp32 .ieeeValue x.bf)
  rw [one_preserves_widened]

def Corresponds (s t : State Word) (left right : RegionName) (shift width : Nat) : Prop :=
  ∀ i, i < width → s.mem left (shift+i) = t.mem right i

theorem row_div_shift (row count lane : Nat) (positive : 0 < lane) :
    (row*lane+count)/lane = row+count/lane := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.add_comm]

theorem row_mod_shift (row count lane : Nat) : (row*lane+count)%lane = count%lane :=
  Nat.mul_add_mod_self_right _ _ _

theorem chunk_index {first width item arity : Nat}
    (bounds : first+width≤arity) (inside : item<width) :
    (first+item)%arity = first+item ∧ item%width = item := by
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt inside⟩

theorem row_index {first width item unit : Nat} (valid : 0<unit)
    (inside : item < width*unit) :
    (first*unit+item)/unit = first+item/unit ∧
    (first*unit+item)%unit = item%unit ∧ item/unit < width :=
  ⟨row_div_shift _ _ _ valid,row_mod_shift _ _ _,(Nat.div_lt_iff_lt_mul valid).mpr inside⟩

#axiomsClean one_preserves_widened
#axiomsClean source_upstream
#axiomsClean row_div_shift
#axiomsClean row_mod_shift
#axiomsClean row_index
end
end VeriTile.Triton.FP.ChunkedLM.DX
