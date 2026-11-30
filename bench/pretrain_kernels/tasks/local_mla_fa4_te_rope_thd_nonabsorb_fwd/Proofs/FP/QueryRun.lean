import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQuerySeed
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryNorm
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QuerySource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.QueryRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model tokens sixteen16 one16 queryWord initialLatent headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (keep write_frame)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ProjectionRun (Prepared)
open QuerySource (template templateBounds names transfer rename_source)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds

private theorem partition (shifted : Bool) :
    ((template shifted).drop 80).take 8 ++
      (((template shifted).drop 88).take 41 ++ ((template shifted).drop 129).take 8) =
      ((template shifted).drop 80).take 57 := by
  cases shifted <;> rfl

#axiomsClean partition

private def query (s : State Word) (port : RegionName) : Prop :=
  MemoryAs s port 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

private theorem template_run (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : MemoryAs s "input0" 131072 (fun i => bf (tokens i)))
    (projection : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)))
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16))
    (heads : MemoryAs s "candidate_vto_copy_2" 393216
      (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))) :
    ∃ t, Trace (model M) templateBounds ((template shifted).drop 80 |>.take 57) s t ∧
      query t "candidate_vmm_1" := by
  have w : MemoryAs s "candidate_vto_copy" 131072 (fun i =>
      bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i live
    have word := projection i live
    by_cases h : i % 512 = 0
    · simpa only [initialLatent, decide_eq_true h, if_pos h, if_true] using word
    · simpa only [initialLatent, decide_eq_false h, if_neg h, if_false] using word
  obtain ⟨a, runA, preserveA, seed⟩ := CandidateQuerySeed.execute M shifted templateBounds s
    (fun i live => input i (by omega)) w (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame : Frames [("candidate_vmm", 32768)] s a := write_frame preserveA
  obtain ⟨b, runB, normalized, keepB⟩ := CandidateQueryNorm.execute M shifted a seed
    (keep frame (by decide) gain)
  obtain ⟨t, runT, _, values⟩ := CandidateQueryHeads.execute M shifted templateBounds b normalized
    (keep (frame.append keepB) (by decide) heads) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, pin (runA.concat (runB.concat runT)) (partition shifted), values⟩

#axiomsClean template_run

theorem candidate (M : Algebra Word) (shifted : Bool) (s : State Word)
    (prepared : Prepared "candidate_" s) :
    ∃ t, Trace (model M) bounds ((SourceLayout.candidateBody shifted).drop 80 |>.take 57) s t ∧
      query t "candidate_vmm_1" := by
  obtain ⟨t, ran, words⟩ := template_run M shifted s prepared.input
    prepared.queryProjection prepared.queryGain prepared.queryHeads
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace
    (model M) templateBounds bounds _ (transfer Bool.false shifted) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safety⟩ (SourceLayout.candidate_query shifted), words⟩

#axiomsClean candidate

private theorem inverse_words (p : Renaming) {s : State Word}
    {r q : RegionName} {n : Nat} {word : Nat → Cell Word}
    (renamed : p.regions r = q) (data : MemoryAs s q n word) :
    MemoryAs (relabel p.symm s) r n word := by
  intro i live
  have inverse : p.symm.regions q = r :=
    (congrArg p.regions.symm renamed).symm.trans (p.regions.symm_apply_apply r)
  have address := congrArg (fun k => (relabel p.symm s).mem k i) inverse
  exact address.symm.trans ((relabel_mem p.symm s q i).trans (data i live))

#axiomsClean inverse_words

private theorem input_port : names.regions "input0" = "input0" := by decide +kernel
private theorem projection_port : names.regions "candidate_vto_copy" = "vto_copy" := by decide +kernel
private theorem gain_port : names.regions "candidate_vto_copy_1" = "vto_copy_1" := by decide +kernel
private theorem heads_port : names.regions "candidate_vto_copy_2" = "vto_copy_2" := by decide +kernel
private theorem output_port : names.regions "candidate_vmm_1" = "vmm_1" := by decide +kernel

#axiomsClean input_port
#axiomsClean projection_port
#axiomsClean gain_port
#axiomsClean heads_port
#axiomsClean output_port

attribute [local irreducible] ProjectionCorrespondence.names in
private theorem mapped_safety {M : Algebra Word} (shifted : Bool) (s t : State Word)
    (ran : Trace M templateBounds ((template shifted).drop 80 |>.take 57) s t) :
    Safety.traceSafeList M (sourceBounds names bounds) ((template shifted).drop 80 |>.take 57) s := by
  let bound := if Bool.true then sourceBounds names bounds else bounds
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M templateBounds bound
    ((template shifted).drop 80 |>.take 57) (transfer (M := M) Bool.true shifted) s ran.safe
  have eq : bound = sourceBounds names bounds := rfl
  exact eq ▸ safety

#axiomsClean mapped_safety

attribute [local irreducible] relabel ProjectionCorrespondence.names SourceLayout.referenceBody in
private theorem mapped_run (M : Algebra Word) (shifted : Bool) (s t : State Word)
    (ran : Trace M templateBounds ((template shifted).drop 80 |>.take 57) (relabel names.symm s) t) :
    Trace M bounds ((SourceLayout.referenceBody shifted).drop 195 |>.take 57) s (relabel names t) := by
  have checked := mapped_safety shifted (relabel names.symm s) t ran
  obtain ⟨executed, safe⟩ := (rename_source shifted).transfer M bounds s t ran.ran checked
  exact ⟨executed, safe⟩

#axiomsClean mapped_run

attribute [local irreducible] relabel ProjectionCorrespondence.names SourceLayout.referenceBody in
theorem reference (M : Algebra Word) (shifted : Bool) (s : State Word)
    (prepared : Prepared "" s) :
    ∃ t, Trace (model M) bounds ((SourceLayout.referenceBody shifted).drop 195 |>.take 57) s t ∧
      query t "vmm_1" := by
  have input := inverse_words names input_port prepared.input
  have projection := inverse_words names projection_port prepared.queryProjection
  have gain := inverse_words names gain_port prepared.queryGain
  have heads := inverse_words names heads_port prepared.queryHeads
  obtain ⟨t, ran, words⟩ := template_run M shifted (relabel names.symm s)
    input projection gain heads
  refine ⟨relabel names t, mapped_run (model M) shifted s t ran, ?_⟩
  intro i live
  exact (congrArg (fun r => (relabel names t).mem r i) output_port).symm.trans
    ((relabel_mem names t "candidate_vmm_1" i).trans (words i live))

#axiomsClean reference


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.QueryRun
