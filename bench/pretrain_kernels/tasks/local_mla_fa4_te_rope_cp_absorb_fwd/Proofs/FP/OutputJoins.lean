import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1416
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1389

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice557
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice583

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.OutputJoins

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body machine)
open CandidatePrefix (next keep)
open Matrix.Slice557
open Matrix.Slice1416
open Pointwise.Slice583
open Pointwise.Slice1389

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

theorem first_value_join (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 4096 ≤ n) (data : Matrix.FirstPanel.At442.FirstValueRows s) :
    At621.FirstValues (At616.evaluate (AngleWords.base rest) n reuse s).val := by
  intro g i
  rw [At616.first_mem _ n reuse s g i fits, data g i, read_bf]
  rfl

private theorem same_region (reuse : Bool) : At1416.headRegion reuse = At1411.joinedRegion reuse := by
  cases reuse <;> rfl

theorem join_heads (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 1024 ≤ n) (data : At621.FirstRows s) :
    At1416.JoinedHeads reuse (At1411.evaluate (AngleWords.base rest) n reuse s).val := by
  intro i
  let g : Fin 8 := ⟨i.val / 128 % 8, Nat.mod_lt _ (by decide)⟩
  let k : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  rw [same_region, At1411.first_mem _ n reuse s i fits]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vbmm_6" (g.val * 4096 + k.val)).read .bf16)) = _
  rw [data g k, read_bf]
  rfl

#axiomsClean first_value_join
#axiomsClean join_heads

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.OutputJoins
