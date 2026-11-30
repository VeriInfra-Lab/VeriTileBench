import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateHeadProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseRotaryAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open SparseCandidateHeadProjection (machine)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

private abbrev suffix := CandidatePair.donorBody.drop 706
private abbrev former := CandidatePair.former
private abbrev limits := BufferBounds.bounds
private abbrev body := CandidatePair.targetBody

theorem rotate (rest : Algebra Word) (s706 : State Word)
    (key : MemoryAs s706 "candidate_vsum_3" 16384 (fun _ => bf plus16))
    (query : MemoryAs s706 "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) former (suffix.take 105) s706 t ∧
      MemoryAs t "candidate_vadd_19" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_11" 393216 (fun _ => bf plus16) := by
  have p706 : Trace (machine rest) former (suffix.take 0) s706 s706 := by
    simp only [List.take_zero]
    exact ⟨by simp only [run], Safety.traceSafeList_nil _ _ _⟩
  obtain ⟨s711, run706, words706⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage706.execute_zero rest s706
    key
  have p711 := concatenate_prefix (body := suffix) (offset := 0) (count := 5) p706
    (by simpa only [suffix, List.drop_drop] using run706)
  obtain ⟨s716, run711, words711⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage711.execute_zero rest s711
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 5) p706 p711 _ (by decide +kernel) key)
  have p716 := concatenate_prefix (body := suffix) (offset := 5) (count := 5) p711
    (by simpa only [suffix, List.drop_drop] using run711)
  obtain ⟨s721, run716, words716⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage716.execute_zero rest s716
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 10) p706 p716 _ (by decide +kernel) key)
  have p721 := concatenate_prefix (body := suffix) (offset := 10) (count := 5) p716
    (by simpa only [suffix, List.drop_drop] using run716)
  obtain ⟨s726, run721, words721⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage721.execute_zero rest s721
    words716
  have p726 := concatenate_prefix (body := suffix) (offset := 15) (count := 5) p721
    (by simpa only [suffix, List.drop_drop] using run721)
  obtain ⟨s731, run726, words726⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage726.execute_zero rest s726
    (SparsePrefixReadback.carry (body := suffix) (start := 10) (count := 10) p716 p726 _ (by decide +kernel) words711)
    words721
  have p731 := concatenate_prefix (body := suffix) (offset := 20) (count := 5) p726
    (by simpa only [suffix, List.drop_drop] using run726)
  obtain ⟨s736, run731, words731⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage731.execute_zero rest s731
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 25) p706 p731 _ (by decide +kernel) key)
  have p736 := concatenate_prefix (body := suffix) (offset := 25) (count := 5) p731
    (by simpa only [suffix, List.drop_drop] using run731)
  obtain ⟨s741, run736, words736⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage736.execute_zero rest s736
    (SparsePrefixReadback.carry (body := suffix) (start := 5) (count := 25) p711 p736 _ (by decide +kernel) words706)
    words731
  have p741 := concatenate_prefix (body := suffix) (offset := 30) (count := 5) p736
    (by simpa only [suffix, List.drop_drop] using run736)
  obtain ⟨s746, run741, words741⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage741.execute_zero rest s741
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 35) p706 p741 _ (by decide +kernel) query)
  have p746 := concatenate_prefix (body := suffix) (offset := 35) (count := 5) p741
    (by simpa only [suffix, List.drop_drop] using run741)
  obtain ⟨s751, run746, words746⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage746.execute_zero rest s746
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 40) p706 p746 _ (by decide +kernel) query)
  have p751 := concatenate_prefix (body := suffix) (offset := 40) (count := 5) p746
    (by simpa only [suffix, List.drop_drop] using run746)
  obtain ⟨s756, run751, words751⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage751.execute_zero rest s751
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 45) p706 p751 _ (by decide +kernel) query)
  have p756 := concatenate_prefix (body := suffix) (offset := 45) (count := 5) p751
    (by simpa only [suffix, List.drop_drop] using run751)
  obtain ⟨s761, run756, words756⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage756.execute_zero rest s756
    words751
  have p761 := concatenate_prefix (body := suffix) (offset := 50) (count := 5) p756
    (by simpa only [suffix, List.drop_drop] using run756)
  obtain ⟨s766, run761, words761⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage761.execute_zero rest s761
    (SparsePrefixReadback.carry (body := suffix) (start := 45) (count := 10) p751 p761 _ (by decide +kernel) words746)
    words756
  have p766 := concatenate_prefix (body := suffix) (offset := 55) (count := 5) p761
    (by simpa only [suffix, List.drop_drop] using run761)
  obtain ⟨s771, run766, words766⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage766.execute_zero rest s766
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 60) p706 p766 _ (by decide +kernel) query)
  have p771 := concatenate_prefix (body := suffix) (offset := 60) (count := 5) p766
    (by simpa only [suffix, List.drop_drop] using run766)
  obtain ⟨s776, run771, words771⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage771.execute_zero rest s771
    (SparsePrefixReadback.carry (body := suffix) (start := 40) (count := 25) p746 p771 _ (by decide +kernel) words741)
    words766
  have p776 := concatenate_prefix (body := suffix) (offset := 65) (count := 5) p771
    (by simpa only [suffix, List.drop_drop] using run771)
  obtain ⟨s781, run776, words776⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage776.execute_zero rest s776
    (SparsePrefixReadback.carry (body := suffix) (start := 25) (count := 45) p731 p776 _ (by decide +kernel) words726)
  have p781 := concatenate_prefix (body := suffix) (offset := 70) (count := 5) p776
    (by simpa only [suffix, List.drop_drop] using run776)
  obtain ⟨s786, run781, words781⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage781.execute_zero rest s781
    (SparsePrefixReadback.carry (body := suffix) (start := 35) (count := 40) p741 p781 _ (by decide +kernel) words736)
  have p786 := concatenate_prefix (body := suffix) (offset := 75) (count := 5) p781
    (by simpa only [suffix, List.drop_drop] using run781)
  obtain ⟨s791, run786, words786⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage786.execute_zero rest s786
    (SparsePrefixReadback.carry (body := suffix) (start := 75) (count := 5) p781 p786 _ (by decide +kernel) words776)
    words781
  have p791 := concatenate_prefix (body := suffix) (offset := 80) (count := 5) p786
    (by simpa only [suffix, List.drop_drop] using run786)
  obtain ⟨s796, run791, words791⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage791.execute_zero rest s791
    (SparsePrefixReadback.carry (body := suffix) (start := 60) (count := 25) p766 p791 _ (by decide +kernel) words761)
  have p796 := concatenate_prefix (body := suffix) (offset := 85) (count := 5) p791
    (by simpa only [suffix, List.drop_drop] using run791)
  obtain ⟨s801, run796, words796⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage796.execute_zero rest s796
    (SparsePrefixReadback.carry (body := suffix) (start := 70) (count := 20) p776 p796 _ (by decide +kernel) words771)
  have p801 := concatenate_prefix (body := suffix) (offset := 90) (count := 5) p796
    (by simpa only [suffix, List.drop_drop] using run796)
  obtain ⟨s806, run801, words801⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage801.execute_zero rest s801
    (SparsePrefixReadback.carry (body := suffix) (start := 90) (count := 5) p796 p801 _ (by decide +kernel) words791)
    words796
  have p806 := concatenate_prefix (body := suffix) (offset := 95) (count := 5) p801
    (by simpa only [suffix, List.drop_drop] using run801)
  obtain ⟨s811, run806, words806⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage806.execute_zero rest s806
    (SparsePrefixReadback.carry (body := suffix) (start := 0) (count := 100) p706 p806 _ (by decide +kernel) query)
    words801
  have p811 := concatenate_prefix (body := suffix) (offset := 100) (count := 5) p806
    (by simpa only [suffix, List.drop_drop] using run806)
  exact ⟨s811, p811, (SparsePrefixReadback.carry (body := suffix) (start := 85) (count := 20) p791 p811 _ (by decide +kernel) words786), words806⟩

structure Ready (s : State Word) : Prop where
  heads : MemoryAs s "candidate_vadd_14" 131072 (fun i => bf (SparseCandidateLatentDot.resultWord (i / 512)))
  key : MemoryAs s "candidate_vadd_19" 16384 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16)

attribute [local irreducible] relabel in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (machine rest) limits (body.take 811) s t ∧ Ready t := by
  obtain ⟨a, front, saved⟩ := SparseCandidateHeadProjection.candidate rest s input dy
  let names := CandidatePair.names
  obtain ⟨t, donor, k, q⟩ := rotate rest (relabel names.symm a)
    (source_memory (names := names) (by decide +kernel) saved.key)
    (source_memory (names := names) (by decide +kernel) saved.query)
  have actual := SparseTraceSlice.transfer (machine rest) CandidatePair.correspondence (CandidatePair.bounded _)
    706 105 a t donor
  have whole := concatenate_prefix (body := body) (offset := 706) (count := 105) front actual
  exact ⟨relabel names t, whole, ⟨SparsePrefixReadback.carry (body := body) (start := 706) (count := 105)
    front whole _ (by decide +kernel) saved.heads,
    target_memory (names := names) (by decide +kernel) k, target_memory (names := names) (by decide +kernel) q⟩⟩

#axiomsClean rotate
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseRotaryAdjoints
