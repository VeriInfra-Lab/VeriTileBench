import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original0Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original1Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original2Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original4Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original5Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original6Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original9Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def originalProjectionPorts : List (RegionName × Nat) := [
  ("parameter0", 131072),
  ("parameter1", 256),
  ("parameter2", 524288),
  ("parameter3", 163840),
  ("parameter4", 256),
  ("parameter5", 917504),
  ("parameter6", 1048576),
  ("vadd", 256),
  ("vadd_1", 256),
  ("vmul", 131072),
  ("vmul_1", 256),
  ("vmul_2", 524288),
  ("vmul_3", 163840),
  ("vmul_4", 256),
  ("vmul_5", 917504),
  ("vmul_6", 1048576),
  ("vto_copy", 131072)]

/-- The shared prefix only requires the capacities of the regions it uses. -/
theorem original_trace_source {M : Algebra Word} {b : RegionName → Nat} {s t : State Word}
    {code stage : List ComputeStmt} (source : code = stage)
    (ran : run M stage s = some t) (safe : Safety.traceSafeList M b stage s) :
    Trace M b code s t :=
  Eq.mp (congrArg (fun body => Trace M b body s t) source.symm) ⟨ran,safe⟩


end
end VeriTile.Triton.FP.HD256NonAbsorbScore
