import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At324
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FullRotationRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf tokens model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody
private abbrev part (start len : Nat) := (body.drop start).take len

open PanelSafety.Pointwise.At324.At324 (evaluate)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

def Latent (s : State Word) : Prop :=
  ∀ i < 165888, i % 576 < 512 → s.mem "candidate_vcat_7" i = bf ScoreWitness.keyLatent

def Rotary (s : State Word) : Prop :=
  ∀ i < 165888, 512 ≤ i % 576 → ∃ sign, s.mem "candidate_vcat_7" i = bf (FP.round .bf16 .ieeeValue 0 sign)

private theorem cast_latent (rest : Algebra Word) :
    (backend rest).cast none .bf16 .bf16 (store16 ScoreWitness.keyLatent) = store16 ScoreWitness.keyLatent := rfl

private theorem cast_zero (rest : Algebra Word) (sign : Bool) :
    (backend rest).cast none .bf16 .bf16 (store16 (FP.round .bf16 .ieeeValue 0 sign)) =
      store16 (FP.round .bf16 .ieeeValue 0 sign) := by cases sign <;> rfl

private theorem read_latent (rest : Algebra Word) (s : State Word) (n : Nat) (fit : 165888 ≤ n)
    (data : MemoryAs s "candidate_vto_copy_21" 147456 (fun _ => bf ScoreWitness.keyLatent)) :
    Latent (evaluate (primitive rest) n s).val := by
  intro i hi lane
  simp only [evaluate]
  erw [dense_at n "candidate_vcat_7" _ _ i (hi.trans_le fit)]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, lane]
  let addr := (i / 576 % 288 * 512 + i % 576) / 512 % 288 * 512 + i % 576 % 512
  have bounded : addr < 147456 := by dsimp [addr]; omega
  change Cell.mk .bf16 ((backend rest).cast none .bf16 .bf16 ((s.mem "candidate_vto_copy_21" addr).read .bf16)) = _
  rw [data addr bounded, read_bf, cast_latent]
  rfl

private theorem read_rotary (rest : Algebra Word) (s : State Word) (n : Nat) (fit : 165888 ≤ n)
    (data : ZeroMemory s "candidate_vcat_6" 18432) : Rotary (evaluate (primitive rest) n s).val := by
  intro i hi lane
  let off := i / 576 % 288 * 64 + (i % 576 - 512)
  let addr := off / 64 % 288 * 64 + (i % 576 - 512) % 64
  have bounded : addr < 18432 := by dsimp [addr]; omega
  obtain ⟨sign,word⟩ := data addr bounded
  refine ⟨sign,?_⟩
  simp only [evaluate]
  erw [dense_at n "candidate_vcat_7" _ _ i (hi.trans_le fit)]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, Nat.not_lt.mpr lane]
  change Cell.mk .bf16 ((backend rest).cast none .bf16 .bf16 ((s.mem "candidate_vcat_6" addr).read .bf16)) = _
  rw [word, read_bf]
  cases sign <;> rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vto_copy_21" 147456 (fun _ => bf ScoreWitness.keyLatent))
    (rotary : ZeroMemory s "candidate_vcat_6" 18432) :
    ∃ t, Trace (backend rest) bounds (part 324 5) s t ∧ Latent t ∧ Rotary t :=
  ⟨_,PanelSafety.Pointwise.At324.At324.execute (primitive rest) s,
    read_latent rest s 165888 (by decide) latent,read_rotary rest s 165888 (by decide) rotary⟩
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey
