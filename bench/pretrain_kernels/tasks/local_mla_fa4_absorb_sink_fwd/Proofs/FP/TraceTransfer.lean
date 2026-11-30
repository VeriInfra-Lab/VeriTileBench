import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.Structural.RegisterRenaming

open VeriTile Triton
open VeriTile.Triton.FP.StableTopKScratch (Trace)

/-- Package the preserved execution and safety checks in the trace used by the
program assembly proofs. -/
theorem ProgramCorrespondence.transfer_trace {names : Renaming}
    {left right : List ComputeStmt} (same : ProgramCorrespondence names left right)
    {α : Type} [Inhabited α] (M : Algebra α) (limits : RegionName → Nat) (s t : State α)
    (ran : run M left (relabel names.symm s) = some t)
    (safe : Safety.traceSafeList M (sourceBounds names limits) left (relabel names.symm s)) :
    Trace M limits right s (relabel names t) := by
  obtain ⟨ran, safe⟩ := same.transfer M limits s t ran safe
  exact ⟨ran, safe⟩

#axiomsClean ProgramCorrespondence.transfer_trace

end VeriTile.Triton.FP.Structural.RegisterRenaming
