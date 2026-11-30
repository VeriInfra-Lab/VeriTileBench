import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.SelectedAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.OtherPanels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.SelectedOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateSchedule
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

open local_mla_fa4_absorb_seqused_fwd.CandidatePreparation (Prefix keep_zeros)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth withKeyWidth)
theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) bounds body (job.initial WitnessInput.sample) t ∧ t.mem "out" 32768 = bf plus16 := by
  have width : (machine rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth :=
    local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource.literal_width rest
  obtain ⟨x,stem,ready⟩ := CandidatePreparation.execute (withKeyWidth rest) _ (WitnessInput.parameters job) (WitnessInput.tokens_all job) width
  obtain ⟨y,early⟩ := OtherPanels.before_panel rest x
  have inputs : Prefix y := by
    refine ⟨⟨keep early (by decide +kernel) ready.projected.query,
      keep early (by decide +kernel) ready.projected.latent,
      keep early (by decide +kernel) ready.projected.normalized,
      keep early (by decide +kernel) ready.projected.keyHeads,
      keep early (by decide +kernel) ready.projected.outputWeight⟩,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨sign,word⟩ := ready.queryRotary i hi
      exact ⟨sign,(preserved _ "candidate_vcat_5" i _ (by decide +kernel) x y early.ran).trans word⟩
    · intro i hi act
      exact (preserved _ "candidate_vcat_7" i _ (by decide +kernel) x y early.ran).trans (ready.keyLatent i hi act)
    · intro i hi act
      obtain ⟨sign,word⟩ := ready.keyRotary i hi act
      exact ⟨sign,(preserved _ "candidate_vcat_7" i _ (by decide +kernel) x y early.ran).trans word⟩
    · exact (preserved _ "candidate_vcat_4" 64 _ (by decide +kernel) x y early.ran).trans ready.selection
  obtain ⟨z,run,observed⟩ := SelectedAttention.execute rest y inputs
  obtain ⟨u,late⟩ := OtherPanels.after_panel rest z
  have heads : SelectedOutput.SelectedPanel u := by
    intro g i
    exact (preserved _ "candidate_vbmm_20" _ _ (by decide +kernel) z u late.ran).trans (observed g i)
  have panels := run.concat late
  obtain ⟨v,project,zero⟩ := SelectedOutput.project rest u heads (keep panels (by decide +kernel) inputs.projected.outputWeight)
  have tail := panels.concat project
  obtain ⟨t,store,output⟩ := SelectedOutput.write rest v
    ((preserved _ "candidate_vcat_4" 64 _ (by decide +kernel) y v tail.ran).trans inputs.selection) zero
  exact ⟨t,pin (stem.concat (early.concat (tail.concat store))) (by rfl),output⟩
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateSchedule
