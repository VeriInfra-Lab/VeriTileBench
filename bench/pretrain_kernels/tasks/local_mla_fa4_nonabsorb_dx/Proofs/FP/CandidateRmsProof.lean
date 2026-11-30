import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.KeyProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.KeyCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.KeyNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.QueryProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.QueryCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRms.QueryNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateSaved

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateRmsProof

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (initial : Trace M caps (slice offset first) s a)
    (ending : Trace M caps (slice (offset + first) last) a t) :
    Trace M caps (slice offset (first + last)) s t := by
  apply pin (initial.concat ending)
  simp only [slice, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
theorem key (rest : Algebra Word) (s : State Word)
    (gain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16))
    (raw : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => fp sixteen32))
    (inverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16))
    (input : MemoryAs s "candidate_vselect_backward" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps (slice 677 71) s t ∧
      MemoryAs t "candidate_vto_copy_41" 65536 (fun _ => bf plus16) := by
  obtain ⟨s682, step677, word682⟩ := CandidateRms.Stage677.execute rest s
    input
  have through682 := step677
  obtain ⟨s687, step682, word687⟩ := CandidateRms.Stage682.execute rest s682
    word682
    (keep through682 (by decide +kernel) gain)
  have through687 := stitch 677 5 5 through682 step682
  obtain ⟨s692, step687, word692⟩ := CandidateRms.Stage687.execute rest s687
    word687
    (keep through687 (by decide +kernel) raw)
  have through692 := stitch 677 10 5 through687 step687
  obtain ⟨s697, step692, word697⟩ := CandidateRms.Stage692.execute rest s692
    (keep (step687) (by decide +kernel) word687)
    (keep through692 (by decide +kernel) inverse)
  have through697 := stitch 677 15 5 through692 step692
  obtain ⟨s703, step697, word703⟩ := CandidateRms.Stage697.execute rest s697
    (keep (step692) (by decide +kernel) word692)
  have through703 := stitch 677 20 6 through697 step697
  obtain ⟨s708, step703, word708⟩ := CandidateRms.Stage703.execute rest s703
    (keep through703 (by decide +kernel) inverse)
  have through708 := stitch 677 26 5 through703 step703
  obtain ⟨s713, step708, word713⟩ := CandidateRms.Stage708.execute rest s708
    (keep (step703) (by decide +kernel) word703)
  have through713 := stitch 677 31 5 through708 step708
  obtain ⟨s718, step713, word718⟩ := CandidateRms.Stage713.execute rest s713
    word713
    (keep (step708) (by decide +kernel) word708)
  have through718 := stitch 677 36 5 through713 step713
  obtain ⟨s723, step718, word723⟩ := CandidateRms.Stage718.execute rest s718
    word718
  have through723 := stitch 677 41 5 through718 step718
  obtain ⟨s728, step723, word728⟩ := CandidateRms.Stage723.execute rest s723
    (keep through723 (by decide +kernel) raw)
  have through728 := stitch 677 46 5 through723 step723
  obtain ⟨s733, step728, word733⟩ := CandidateRms.Stage728.execute rest s728
    word728
  have through733 := stitch 677 51 5 through728 step728
  obtain ⟨s738, step733, word738⟩ := CandidateRms.Stage733.execute rest s733
    (keep (step723.concat (step728)) (by decide +kernel) word723)
    word733
  have through738 := stitch 677 56 5 through733 step733
  obtain ⟨s743, step738, word743⟩ := CandidateRms.Stage738.execute rest s738
    (keep (step697.concat (step703.concat (step708.concat (step713.concat (step718.concat (step723.concat (step728.concat (step733)))))))) (by decide +kernel) word697)
    word738
  have through743 := stitch 677 61 5 through738 step738
  obtain ⟨s748, step743, word748⟩ := CandidateRms.Stage743.execute rest s743
    word743
  have through748 := stitch 677 66 5 through743 step743
  exact ⟨s748, through748, word748⟩

#axiomsClean key

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
theorem query (rest : Algebra Word) (s : State Word)
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16))
    (raw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32))
    (inverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16))
    (input : MemoryAs s "candidate_vmm_6" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps (slice 769 71) s t ∧
      MemoryAs t "candidate_vto_copy_43" 65536 (fun _ => bf plus16) := by
  obtain ⟨s774, step769, word774⟩ := CandidateRms.Stage769.execute rest s
    input
  have through774 := step769
  obtain ⟨s779, step774, word779⟩ := CandidateRms.Stage774.execute rest s774
    word774
    (keep through774 (by decide +kernel) gain)
  have through779 := stitch 769 5 5 through774 step774
  obtain ⟨s784, step779, word784⟩ := CandidateRms.Stage779.execute rest s779
    word779
    (keep through779 (by decide +kernel) raw)
  have through784 := stitch 769 10 5 through779 step779
  obtain ⟨s789, step784, word789⟩ := CandidateRms.Stage784.execute rest s784
    (keep (step779) (by decide +kernel) word779)
    (keep through784 (by decide +kernel) inverse)
  have through789 := stitch 769 15 5 through784 step784
  obtain ⟨s795, step789, word795⟩ := CandidateRms.Stage789.execute rest s789
    (keep (step784) (by decide +kernel) word784)
  have through795 := stitch 769 20 6 through789 step789
  obtain ⟨s800, step795, word800⟩ := CandidateRms.Stage795.execute rest s795
    (keep through795 (by decide +kernel) inverse)
  have through800 := stitch 769 26 5 through795 step795
  obtain ⟨s805, step800, word805⟩ := CandidateRms.Stage800.execute rest s800
    (keep (step795) (by decide +kernel) word795)
  have through805 := stitch 769 31 5 through800 step800
  obtain ⟨s810, step805, word810⟩ := CandidateRms.Stage805.execute rest s805
    word805
    (keep (step800) (by decide +kernel) word800)
  have through810 := stitch 769 36 5 through805 step805
  obtain ⟨s815, step810, word815⟩ := CandidateRms.Stage810.execute rest s810
    word810
  have through815 := stitch 769 41 5 through810 step810
  obtain ⟨s820, step815, word820⟩ := CandidateRms.Stage815.execute rest s815
    (keep through815 (by decide +kernel) raw)
  have through820 := stitch 769 46 5 through815 step815
  obtain ⟨s825, step820, word825⟩ := CandidateRms.Stage820.execute rest s820
    word820
  have through825 := stitch 769 51 5 through820 step820
  obtain ⟨s830, step825, word830⟩ := CandidateRms.Stage825.execute rest s825
    (keep (step815.concat (step820)) (by decide +kernel) word815)
    word825
  have through830 := stitch 769 56 5 through825 step825
  obtain ⟨s835, step830, word835⟩ := CandidateRms.Stage830.execute rest s830
    (keep (step789.concat (step795.concat (step800.concat (step805.concat (step810.concat (step815.concat (step820.concat (step825)))))))) (by decide +kernel) word789)
    word830
  have through835 := stitch 769 61 5 through830 step830
  obtain ⟨s840, step835, word840⟩ := CandidateRms.Stage835.execute rest s835
    word835
  have through840 := stitch 769 66 5 through835 step835
  exact ⟨s840, through840, word840⟩

#axiomsClean query

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateRmsProof
