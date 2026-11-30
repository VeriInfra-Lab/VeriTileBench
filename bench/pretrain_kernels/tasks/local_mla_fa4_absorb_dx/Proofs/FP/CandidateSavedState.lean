import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateSavedState

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen16 sixteen32 inverse16 queryWord)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

noncomputable section

structure Saved (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  queryWeight : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateSavedState
