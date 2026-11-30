import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateExecution
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QueryTailWords
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen32 inverse16 one16 sixteen16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12500000
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (initial : Trace M caps (slice offset first) s a)
    (ending : Trace M caps (slice (offset + first) last) a t) :
    Trace M caps (slice offset (first + last)) s t := by
  apply pin (initial.concat ending)
  simp only [slice, ← List.drop_drop, ← List.take_add]


private theorem normalizeQuery (rest : Algebra Word) (s : State Word)
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16))
    (raw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32))
    (inverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) (input : MemoryAs s "candidate_vmm_6" 65536 (fun _ => bf plus16)) :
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

theorem execute (rest : Algebra Word) (s : State Word)
    (rotated : ZeroMemory s "candidate_vcat_5" 393216)
    (heads : MemoryAs s "candidate_vto_copy_2" 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16)))
    (raw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32))
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16))
    (inverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16))
    (weights : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)))
    (keyOut : s.mem "candidate_vmm_5" 0 = bf plus16) :
    ∃ t, Trace (machine rest) caps (slice 761 96) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, weighted, words⟩ := CandidateMatrix.QueryHead.execute rest s rotated heads
  obtain ⟨b, norm, normalized⟩ := normalizeQuery rest a (keep weighted (by decide +kernel) gain)
    (keep weighted (by decide +kernel) raw) (keep weighted (by decide +kernel) inverse) words
  obtain ⟨c, inp, queryOut⟩ := CandidateMatrix.InputFromQuery.execute rest b (fun i hi => ⟨Bool.false, normalized i hi⟩)
    (keep (weighted.concat norm) (by decide +kernel) weights)
  have ran := weighted.concat (norm.concat inp)
  have key := (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (machine rest) "candidate_vmm_5" 0 _
    (by decide +kernel) s c ran.ran).trans keyOut
  obtain ⟨t, final, out⟩ := CandidateOutput.execute rest c key (queryOut 0 (by decide))
  exact ⟨t, pin (ran.concat final) (by rfl), out⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QueryTailWords
