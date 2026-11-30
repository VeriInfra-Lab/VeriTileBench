import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf headLane)

structure FirstHeads (s : State Word) (region : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem region (g.val * 192) = bf (headLane side Bool.true)
  later : ∀ (g : Fin 8) (j : Fin 192), j.val ≠ 0 →
    ∃ sign : Bool, s.mem region (g.val * 192 + j.val) = bf (FP.Value.zero .bf16 sign)

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData
