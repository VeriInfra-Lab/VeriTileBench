import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePackedKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At909
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At914
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At928
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At905
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelPacking

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLatentDot (queryWordAt latentWord)
open local_mla_fa4_absorb_fwd



noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def QueryRotation (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 64), ∃ sign,
    s.mem "candidate_vto_copy_52" (g.val * 2048 + i.val) = fp (FP.round .fp32 .ieeeValue 0 sign)

def KeyRotation (s : State Word) : Prop :=
  ∀ i : Fin 64, ∃ sign,
    s.mem "candidate_vto_copy_53" i.val = fp (FP.round .fp32 .ieeeValue 0 sign)

theorem query_rotation (rest : Algebra Word) (n : Nat) (s : State Word)
    (fits : 16384 ≤ n) (zeros : ZeroMemory s "candidate_vcat_5" 147456) :
    QueryRotation (PanelSafety.Pointwise.At909.At909.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val := by
  intro g i
  have hg := g.isLt
  have hi := i.isLt
  have index : g.val * 2048 + i.val < n := by omega
  have top : (g.val * 2048 + i.val) / 64 % 32 = 0 := by omega
  have row : (g.val * 2048 + i.val) / 2048 % 8 = g.val := by omega
  have lane : (g.val * 2048 + i.val) % 64 = i.val := by omega
  obtain ⟨sign, word⟩ := zeros (g.val * 18432 + i.val + 12288) (by omega)
  refine ⟨sign, ?_⟩
  simp only [PanelSafety.Pointwise.At909.At909.evaluate]
  erw [dense_at n "candidate_vto_copy_52" _ _ _ index]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, top, row, lane]
  erw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = _
  apply congrArg fp
  cases sign <;> decide +kernel

theorem key_rotation (rest : Algebra Word) (n : Nat) (s : State Word)
    (fits : 64 ≤ n) (zeros : CandidatePackedKey.Rotary s) :
    KeyRotation (PanelSafety.Pointwise.At914.At914.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val := by
  intro i
  have hi := i.isLt
  have top : i.val / 64 % 32 = 0 := by omega
  have lane : i.val % 64 = i.val := by omega
  obtain ⟨sign, word⟩ := zeros (i.val + 111104) (by omega) (by omega)
  refine ⟨sign, ?_⟩
  simp only [PanelSafety.Pointwise.At914.At914.evaluate]
  erw [dense_at n "candidate_vto_copy_53" _ _ i.val (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, top, lane]
  have normalized : s.mem "candidate_vcat_7" (i.val + 111104) = bf (FP.round .bf16 .ieeeValue 0 sign) := by
    simpa only [Nat.add_comm] using word
  erw [normalized, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.round .bf16 .ieeeValue 0 sign)) = _
  apply congrArg fp
  cases sign <;> decide +kernel

theorem query_latent (rest : Algebra Word) (n : Nat) (s : State Word)
    (fits : 131072 ≤ n) (data : MemoryAs s "candidate_vbmm_18" 131072 PanelSafety.Matrix.At905.At905.outputWord) :
    MemoryAs (PanelSafety.Pointwise.At923.At923.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val "candidate_vto_copy_54" 131072 queryWordAt := by
  intro i hi
  have addr : i / 16384 % 8 * 16384 + i / 512 % 32 * 512 + i % 512 < 131072 := by omega
  have lane : (i / 16384 % 8 * 16384 + i / 512 % 32 * 512 + i % 512) % 512 = i % 512 := by omega
  simp only [PanelSafety.Pointwise.At923.At923.evaluate]
  erw [dense_at n "candidate_vto_copy_54" _ _ i (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat]
  erw [data _ addr, read_bf]
  simp only [PanelSafety.Matrix.At905.At905.outputWord, lane, queryWordAt]
  rfl

theorem key_latent (rest : Algebra Word) (n : Nat) (s : State Word)
    (fits : 16384 ≤ n) (data : CandidatePackedKey.Latent s) :
    MemoryAs (PanelSafety.Pointwise.At928.At928.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val "candidate_vto_copy_55" 16384
      (fun _ => latentWord) := by
  intro i hi
  have addr : i / 512 % 32 * 576 + i % 512 + 110592 < 165888 := by omega
  have lane : (i / 512 % 32 * 576 + i % 512 + 110592) % 576 < 512 := by omega
  simp only [PanelSafety.Pointwise.At928.At928.evaluate]
  erw [dense_at n "candidate_vto_copy_55" _ _ i (hi.trans_le fits)]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat]
  erw [data _ addr lane, read_bf]
  rfl

#axiomsClean query_rotation
#axiomsClean key_rotation
#axiomsClean query_latent
#axiomsClean key_latent

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelPacking
