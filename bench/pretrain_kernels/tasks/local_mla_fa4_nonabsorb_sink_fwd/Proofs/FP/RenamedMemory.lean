import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)

theorem source_memory {names : Renaming} {source target : RegionName} {s : State Word}
    {size : Nat} {value : Nat → Cell Word} (same : names.regions source = target)
    (cells : MemoryAs s target size value) :
    MemoryAs (relabel names.symm s) source size value := by
  intro i inside
  change s.mem (names.regions source) i = value i
  rw [same]
  exact cells i inside

theorem target_memory {names : Renaming} {source target : RegionName} {s : State Word}
    {size : Nat} {value : Nat → Cell Word} (same : names.regions source = target)
    (cells : MemoryAs s source size value) :
    MemoryAs (relabel names s) target size value := by
  intro i inside
  rw [← same, relabel_mem]
  exact cells i inside

#axiomsClean source_memory
#axiomsClean target_memory

end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
