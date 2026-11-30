import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original4Flow

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def QueryConcat (s : State Word) : Prop :=
  ∀ i : Fin 576, s.mem "vcat" i.val = bf16Cell (finiteWord (i.val=0))

def KeyConcat (s : State Word) : Prop :=
  ∀ (j : Fin 128) (i : Fin 576),
    s.mem "vcat_1" (j.val*576+i.val) = bf16Cell (finiteWord (j.val=1 ∧ i.val=0))

def firstScores (j : Fin 128) : FP.Value .bf16 :=
  if j.val=1 then positiveInf16 else plus16

theorem query_address4 (lane : Fin 576) :
    addressLeft4 0 ((0:Fin 128),lane,PUnit.unit)=lane.val := by
  have h := lane.isLt
  simp only [addressLeft4,Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  omega

#axiomsClean query_address4

theorem key_address4 (lane : Fin 576) (j : Fin 128) :
    addressRight4 0 (lane,j,PUnit.unit)=j.val*576+lane.val := by
  have h := lane.isLt
  have hj := j.isLt
  simp only [addressRight4,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  omega


#axiomsClean key_address4
end
end VeriTile.Triton.FP.FA4MLA.Prefill
