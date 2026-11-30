import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import VeriTile.Meta.StatementAudit
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

theorem pin {M : Algebra Word} {limits : RegionName → Nat} {s t : State Word}
    {code source : List ComputeStmt}
    (ran : Trace M limits code s t) (exactSource : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun body => Trace M limits body s t) exactSource) ran

#axiomsClean pin

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources
