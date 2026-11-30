import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateStateRead

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)

theorem read_inverse (p : Renaming) (s : State Word) (r : RegionName) (i : Nat) :
    (relabel p.symm s).mem r i = s.mem (p.regions r) i :=
  (congrArg (fun port => (relabel p.symm s).mem port i) (p.regions.symm_apply_apply r)).symm.trans
    (relabel_mem p.symm s (p.regions r) i)

#axiomsClean read_inverse

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateStateRead
