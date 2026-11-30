import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)

noncomputable section

namespace Query

abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_11" 196608 (fun _ => bf plus16)

end Query

namespace Key

abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_12" 196608 (fun _ => bf plus16)

end Key

namespace Value

abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_13" 131072 (fun _ => bf plus16)

end Value

structure Joined (s : State Word) : Prop where
  query : Query.Joined s
  key : Key.Joined s
  value : Value.Joined s

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin
