import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model witnessRest queryProjection queryHeads
  tokens projectionScale inverse16 sixteen16 one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 26000000

structure Inputs (s : State Word) : Prop where
  wq : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  gq : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  projQ : MemoryAs s "parameter2" 393216 (fun i => fp (queryHeads i))
  wk : MemoryAs s "parameter3" 294912 (fun i => fp (WitnessInput.keyProjection i))
  gk : MemoryAs s "parameter4" 512 (fun _ => fp ScoreWitness.keyGammaParameter)
  projK : MemoryAs s "parameter5" 1048576 (fun i => fp (WitnessInput.keyHeads i))
  wo : MemoryAs s "parameter6" 524288 (fun _ => fp zero32)
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))

abbrev bounds := WitnessInput.bounds

def region (scratch name : String) : RegionName := ⟨scratch ++ name⟩

structure Prepared (scratch : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region scratch "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region scratch "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region scratch "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region scratch "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288 (fun _ => bf plus16)

/-- Projection operands used before the final output-weight multiplication. -/
structure PreparedInputs (scratch : String) (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region scratch "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region scratch "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region scratch "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region scratch "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

theorem write_frame {s t : State Word} {name : RegionName} {size : Nat}
    (fixed : ∀ r off, r ≠ name ∨ size ≤ off → t.mem r off = s.mem r off) :
    Frames [(name,size)] s t :=
  fun r addr outside => fixed r addr (outside (name,size) (List.Mem.head _))

theorem keep {s t : State Word} {names : List (RegionName × Nat)} {r : RegionName}
    {size : Nat} {word : Nat → Cell Word}
    (frame : Frames names s t) (away : ∀ d ∈ names, r ≠ d.1)
    (readable : MemoryAs s r size word) : MemoryAs t r size word :=
  fun offset inside => (frame r offset (fun d present => Or.inl (away d present))).trans
    (readable offset inside)

theorem bind_trace {M : Algebra Word} {s t : State Word} {code exactCode : List ComputeStmt}
    (trace : Trace M bounds code s t) (sourceMatches : code = exactCode) : Trace M bounds exactCode s t :=
  sourceMatches ▸ trace

#axiomsClean keep

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude
