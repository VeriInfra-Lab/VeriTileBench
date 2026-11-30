import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ProjectionReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ProjectionInputs

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp queryProjection tokens sixteen16 one16 gammaScale inverse16 projectionScale queryWord keyWord)
open local_mla_fa4_absorb_fwd
open ProjectionPrelude (region)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000

abbrev scaledGamma := FP.mul .ieeeValue FPWitness.Words.keyGammaParameter gammaScale
abbrev addedGamma := FP.add .ieeeValue scaledGamma one32

structure Inputs (s : State Word) : Prop where
  wq : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  gq : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  projQ : MemoryAs s "parameter2" 393216 (fun i => fp (FPWitness.queryHeads i))
  wk : MemoryAs s "parameter3" 294912 (fun i => fp (WitnessInput.keyProjection i))
  gk : MemoryAs s "parameter4" 512 (fun _ => fp FPWitness.Words.keyGammaParameter)
  projK : MemoryAs s "parameter5" 1048576 (fun i => fp (FPWitness.keyHeads i))
  wo : MemoryAs s "parameter6" 524288 (fun _ => fp zero32)
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))

structure Prepared (scratch : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region scratch "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region scratch "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region scratch "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then one16 else plus16))
  keyWeight : MemoryAs s (region scratch "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf queryWord)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWord else plus16))
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288 (fun _ => bf plus16)


theorem key_gain_word : FP.cast .bf16 .ieeeValue addedGamma = queryWord := by decide +kernel

theorem query_word (i : Nat) :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (FPWitness.queryHeads i) inverse16) =
      (if i / 256 % 192 = 0 ∧ i % 256 = 0 then one16 else plus16) := by
  unfold FPWitness.queryHeads
  split <;> decide +kernel

theorem key_word (i : Nat) :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (FPWitness.keyHeads i) projectionScale) =
      (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWord else plus16) := by
  unfold FPWitness.keyHeads
  split <;> decide +kernel

#axiomsClean key_gain_word
#axiomsClean query_word
#axiomsClean key_word

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ProjectionInputs
