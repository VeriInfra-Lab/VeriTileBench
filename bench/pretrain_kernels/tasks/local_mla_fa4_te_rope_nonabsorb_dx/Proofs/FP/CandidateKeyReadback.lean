import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.EarlierKeyWidenSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.LaterKeyWidenSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateKeyReadback

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (model candidate54 candidate65)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open DonorCandidateScores (at_query at_wide)
open StandardPack (Head16 Head32 keep16 keep32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev slice (start n : Nat) := (body.drop start).take n

structure Keys (s : State Word) : Prop where
  earlier : Head32 s "candidate_vto_copy_29" 196608 Bool.false
  later : Head32 s "candidate_vto_copy_32" 196608 Bool.false

private theorem earlier_layout : slice 319 5 ++ (slice 324 5 ++ slice 329 102) = slice 319 112 := rfl

private theorem later_layout : slice 319 57 ++ (slice 376 5 ++ slice 381 50) = slice 319 112 := rfl

attribute [local irreducible] relabel in
private theorem earlier (M : Algebra Word) (s t : State Word)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (phase : Trace (model M) BufferBounds.bounds (slice 319 112) s t) :
    Head32 t "candidate_vto_copy_29" 196608 Bool.false := by
  let names := EarlierKeyWidenSource.names
  obtain ⟨a, before, rest⟩ := split (pin phase earlier_layout.symm)
  obtain ⟨b, widened, finish⟩ := split rest
  obtain ⟨p, readback, words⟩ := StandardWiden.stage_54 M EarlierKeyWidenSource.former (relabel names.symm a)
    (at_query (m := names.symm) (by decide +kernel) (keep16 before (by decide +kernel) input))
    (by decide +kernel) (by decide +kernel)
  have narrowSource : candidate54.surfaceBody =
      EarlierKeyWidenSource.slice EarlierKeyWidenSource.donor 279 5 := rfl
  have checked := EarlierKeyWidenSource.Slice.execute (model M) a p (pin readback narrowSource)
  have agreed : relabel names p = b := Option.some.inj (checked.ran.symm.trans widened.ran)
  have observed : Head32 b "candidate_vto_copy_29" 196608 Bool.false :=
    agreed ▸ at_wide (m := names) (by decide +kernel) words
  exact keep32 finish (by decide +kernel) observed

attribute [local irreducible] relabel in
private theorem later (M : Algebra Word) (s t : State Word)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (phase : Trace (model M) BufferBounds.bounds (slice 319 112) s t) :
    Head32 t "candidate_vto_copy_32" 196608 Bool.false := by
  let names := LaterKeyWidenSource.names
  obtain ⟨a, before, rest⟩ := split (pin phase later_layout.symm)
  obtain ⟨b, widened, finish⟩ := split rest
  obtain ⟨p, readback, words⟩ := StandardWiden.stage_65 M LaterKeyWidenSource.former (relabel names.symm a)
    (at_query (m := names.symm) (by decide +kernel) (keep16 before (by decide +kernel) input))
    (by decide +kernel) (by decide +kernel)
  have narrowSource : candidate65.surfaceBody =
      LaterKeyWidenSource.slice LaterKeyWidenSource.donor 335 5 := rfl
  have checked := LaterKeyWidenSource.Slice.execute (model M) a p (pin readback narrowSource)
  have agreed : relabel names p = b := Option.some.inj (checked.ran.symm.trans widened.ran)
  have observed : Head32 b "candidate_vto_copy_32" 196608 Bool.false :=
    agreed ▸ at_wide (m := names) (by decide +kernel) words
  exact keep32 finish (by decide +kernel) observed

theorem read (M : Algebra Word) (s t : State Word)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (phase : Trace (model M) BufferBounds.bounds (slice 319 112) s t) :
    Keys t :=
  ⟨earlier M s t input phase, later M s t input phase⟩

#axiomsClean read

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateKeyReadback
