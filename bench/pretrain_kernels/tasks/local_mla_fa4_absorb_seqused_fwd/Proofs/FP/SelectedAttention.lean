import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.SelectedOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At984
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At997

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.SelectedAttention
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model MemoryAs read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody

open PanelSafety.Matrix.At984.At984 (FirstValueRows)
private theorem reordered (rest : Algebra Word) (len : Nat) (s : State Word) (fit : 4096 ≤ len)
    (words : FirstValueRows s) :
    PanelSafety.Matrix.At997.At997.FirstValues (PanelSafety.Pointwise.At992.At992.evaluate (base rest) len s).val := by
  intro g i
  let off := g.val * 512 + i.val
  have hg := g.isLt
  have hi := i.isLt
  have live : off < len := by dsimp [off]; omega
  have head : off / 512 % 8 = g.val := by dsimp [off]; omega
  have row : off / 4096 % 32 = 0 := by dsimp [off]; omega
  have lane : off % 512 = i.val := by dsimp [off]; omega
  change (PanelSafety.Pointwise.At992.At992.evaluate (base rest) len s).val.mem "candidate_vcat_14" off = _
  simp only [PanelSafety.Pointwise.At992.At992.evaluate]
  erw [dense_at len "candidate_vcat_14" _ _ off live]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,integralFloorDiv,integralMod,ofFloat,toFloat,row,head,lane]
  have packed : (g.val * 32) % 256 * 512 + i.val = g.val * 16384 + i.val := by omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vmm_16" ((g.val * 32) % 256 * 512 + i.val)).read .bf16)) = _
  rw [packed,words g i,read_bf]
  rfl

theorem execute (rest : Algebra Word) (s : State Word) (ready : CandidatePreparation.Prefix s) :
    ∃ t, Trace (machine rest) bounds (slice body 905 96) s t ∧ SelectedOutput.SelectedPanel t := by
  let m := base rest
  obtain ⟨x,score,z,w⟩ := FirstPanel.pack_and_score rest s ready.projected ready.queryRotary ready.keyLatent ready.keyRotary
  obtain ⟨y,prob,weights⟩ := FirstPanel.probabilities rest x z w
  have before := score.concat prob
  have latent : CandidatePackedKey.Latent y := fun i hi selected =>
    (preserved (machine rest) "candidate_vcat_7" i _ (by decide +kernel) s y before.ran).trans (ready.keyLatent i hi selected)
  obtain ⟨u,product,values⟩ := PanelSafety.Matrix.At984.At984.execute_weighted m y weights latent
  let v := (PanelSafety.Pointwise.At992.At992.evaluate m 131072 u).val
  have move := PanelSafety.Pointwise.At992.At992.evaluate_trace m u
  have throughPacking := before.concat (product.concat move)
  obtain ⟨t,output,zero,_⟩ := PanelSafety.Matrix.At997.At997.execute_formed m v
    (reordered rest 131072 u (by decide) values) (keep throughPacking (by decide +kernel) ready.projected.keyHeads)
  exact ⟨t,pin (throughPacking.concat output) (by rfl),zero⟩
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.SelectedAttention
