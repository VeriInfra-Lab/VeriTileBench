import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice367
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.PanelPacking

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLatentDot (queryWordAt latentWord)
open local_mla_fa4_absorb_fwd
open Matrix.FirstPanel
open Pointwise.Slice367

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def QueryRotation (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 64), ∃ sign,
    s.mem "candidate_vto_copy_29" (g.val * 768 + i.val) = fp (FP.round .fp32 .ieeeValue 0 sign)

def KeyRotation (s : State Word) : Prop :=
  ∀ i : Fin 64, ∃ sign,
    s.mem "candidate_vto_copy_30" i.val = fp (FP.round .fp32 .ieeeValue 0 sign)

theorem query_rotation (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 6144 ≤ n) (zeros : ZeroMemory s "candidate_vadd_6" 512) :
    QueryRotation (At367.evaluate (AngleWords.base rest) n reuse s).val := by
  intro g i
  have hg := g.isLt
  have hi := i.isLt
  have index : g.val * 768 + i.val < n := by omega
  have top : (g.val * 768 + i.val) / 64 % 12 = 0 := by omega
  have row : (g.val * 768 + i.val) / 768 % 8 = g.val := by omega
  have lane : (g.val * 768 + i.val) % 64 = i.val := by omega
  obtain ⟨sign, word⟩ := zeros (g.val * 64 + i.val) (by omega)
  refine ⟨sign, ?_⟩
  simp only [At367.evaluate]
  erw [dense_at n "candidate_vto_copy_29" _ _ _ index]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, top, row, lane]
  erw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.round .bf16 .ieeeValue 0 sign)) = _
  apply congrArg fp
  cases sign <;> decide +kernel

theorem key_rotation (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ n) (zeros : KeyReorder.Rotary s KeyReorder.output) :
    KeyRotation (At372.evaluate (AngleWords.base rest) n reuse s).val := by
  intro i
  have hi := i.isLt
  have top : i.val / 64 % 12 = 0 := by omega
  have lane : i.val % 64 = i.val := by omega
  obtain ⟨sign, word⟩ := zeros i
  refine ⟨sign, ?_⟩
  simp only [At372.evaluate]
  erw [dense_at n "candidate_vto_copy_30" _ _ i.val (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, top, lane]
  have normalized : s.mem KeyReorder.output (i.val + 512) = bf (FP.round .bf16 .ieeeValue 0 sign) := by
    simpa only [Nat.add_comm] using word
  erw [normalized, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.round .bf16 .ieeeValue 0 sign)) = _
  apply congrArg fp
  cases sign <;> decide +kernel

theorem query_latent (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 49152 ≤ n) (data : MemoryAs s "candidate_vbmm_2" 131072 At363.outputWord) :
    MemoryAs (At381.evaluate (AngleWords.base rest) n reuse s).val "candidate_vto_copy_31" 49152 queryWordAt := by
  intro i hi
  have addr : i / 6144 % 8 * 16384 + i / 512 % 12 * 512 + i % 512 < 131072 := by omega
  have lane : (i / 6144 % 8 * 16384 + i / 512 % 12 * 512 + i % 512) % 512 = i % 512 := by omega
  simp only [At381.evaluate]
  erw [dense_at n "candidate_vto_copy_31" _ _ i (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat]
  erw [data _ addr, read_bf]
  simp only [At363.outputWord, lane, queryWordAt]
  rfl

theorem key_latent (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 6144 ≤ n) (data : KeyReorder.Latent s KeyReorder.output) :
    MemoryAs (At386.evaluate (AngleWords.base rest) n reuse s).val "candidate_vto_copy_32" 6144
      (fun _ => latentWord) := by
  intro i hi
  have addr : i / 512 % 12 * 576 + i % 512 < 73728 := by omega
  have lane : (i / 512 % 12 * 576 + i % 512) % 576 < 512 := by omega
  simp only [At386.evaluate]
  erw [dense_at n "candidate_vto_copy_32" _ _ i (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat]
  erw [data _ addr lane, read_bf]
  rfl

#axiomsClean query_rotation
#axiomsClean key_rotation
#axiomsClean query_latent
#axiomsClean key_latent

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.PanelPacking
