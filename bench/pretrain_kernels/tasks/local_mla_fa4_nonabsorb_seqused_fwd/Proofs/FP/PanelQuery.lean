import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelPointwise

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelQuery

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

set_option maxRecDepth 16000

def headAddress (base i : Nat) : Nat :=
  let p := i / 1536 % 32 * 1024 + i / 192 % 8 * 128 + i % 192 + base
  p / 1024 % 288 * 1536 + p / 128 % 8 * 192 + p % 128

def rotaryAddress (base i : Nat) : Nat :=
  let p := i / 1536 % 32 * 512 + i / 192 % 8 * 64 + (i % 192 - 128) + base
  p / 64 % 8 * 18432 + p / 512 % 288 * 64 + p % 64

def word (headBase rotaryBase : Nat) (s : State Word) (i : Nat) : Word :=
  if i % 192 < 128 then (s.mem "candidate_vmm_1" (headAddress headBase i)).read .bf16
  else (s.mem "candidate_vcat_5" (rotaryAddress rotaryBase i)).read .bf16

private theorem head_fit (row head lane : Nat) :
    row % 288 * 1536 + head % 8 * 192 + lane % 128 < 442368 := by omega

private theorem rotary_fit (head row lane : Nat) :
    head % 8 * 18432 + row % 288 * 64 + lane % 64 < 147456 := by omega

theorem head_bound (base i : Nat) : headAddress base i < 442368 := head_fit _ _ _

theorem rotary_bound (base i : Nat) : rotaryAddress base i < 147456 := rotary_fit _ _ _

end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelQuery
