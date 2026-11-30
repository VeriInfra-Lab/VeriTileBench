import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

private abbrev limits := BufferBounds.bounds

theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code readonly s t ran.ran).trans (data i inside)

theorem extend {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (offset span : Nat) (before : Trace M limits (code.take offset) s t)
    (after : Trace M limits ((code.drop offset).take span) t u) :
    Trace M limits (code.take (offset + span)) s u :=
  TraceSources.pin (before.concat after) (List.take_add (l := code) (i := offset) (j := span)).symm

#axiomsClean keep
#axiomsClean extend

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame
