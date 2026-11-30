import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk5
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk6

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000

private theorem source_tail :
    Kernels.original.surfaceBody.drop 273 =
      (original52.surfaceBody ++ original53.surfaceBody ++ original54.surfaceBody ++
        original55.surfaceBody ++ original56.surfaceBody ++ original57.surfaceBody ++
        original58.surfaceBody) ++
      (original59.surfaceBody ++ original60.surfaceBody ++ original61.surfaceBody ++
        original62.surfaceBody) := rfl

/-- Execute the original score, softmax, value product and final writeback
from the states produced by this kernel's own projection and rotation. -/
theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (fit : OriginalTailFits limits)
    (s : State Word)
    (rotatedQuery : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (rotatedKey : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)))
    (query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) limits (Kernels.original.surfaceBody.drop 273) s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨attention, ran, value, probability, projection⟩ :=
    original_chunk5_with_tail_bounds rest limits fit s rotatedQuery rotatedKey mask query keyValue weights
  obtain ⟨t, output, observed⟩ :=
    original_chunk6_with_tail_bounds rest limits fit attention value probability projection
  exact ⟨t, source_tail.symm ▸ ran.concat output, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalTail
