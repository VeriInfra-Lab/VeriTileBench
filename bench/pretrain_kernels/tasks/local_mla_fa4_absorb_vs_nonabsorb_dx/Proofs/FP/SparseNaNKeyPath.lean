import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRms.KeyProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRms.KeyReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRms.KeyCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRms.KeyNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseKeyPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseKeyInputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Key

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseNaNKeyPath

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_dx.CandidateRmsSource

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

private abbrev machine := local_mla_fa4_hd256_absorb_dx.GradientModel.candidate
private abbrev suffix := donor.drop 811

theorem keep_at_zero {M : Algebra Word} {b : RegionName → Nat} {s a t : State Word}
    {xs : List ComputeStmt} {start count : Nat}
    (front : Trace M b (xs.take start) s a) (whole : Trace M b (xs.take (start+count)) s t)
    (r : RegionName) (unused : ((xs.drop start).take count).all (avoids r) = Bool.true)
    {v : Cell Word} (cell : a.mem r 0 = v) : t.mem r 0 = v := by
  have ran := whole.ran
  rw [List.take_add, run_append, front.ran] at ran
  exact (preserved M r 0 _ unused a t ran).trans cell

theorem execute (rest : Algebra Word) (s811 : State Word) (initial : s811.mem "candidate_vadd_14" 0 = bf nan16) :
    ∃ t, Trace (machine rest) limits (slice body 811 84) s811 t ∧ t.mem "candidate_vmm_9" 0 = bf nan16 := by
  have p811 : Trace (machine rest) former (suffix.take 0) s811 s811 := by
    simp only [List.take_zero]
    exact ⟨by simp only [run], Safety.traceSafeList_nil _ _ _⟩
  obtain ⟨s816, run811, word811⟩ := SparseRms.At811.execute rest s811 initial
  have p816 := concatenate_prefix (body := suffix) (offset := 0) (count := 5) p811
    (by simpa only [suffix, List.drop_drop] using run811)
  obtain ⟨s821, run816, word816⟩ := SparseRms.At816.execute rest s816
    word811
  have p821 := concatenate_prefix (body := suffix) (offset := 5) (count := 5) p816
    (by simpa only [suffix, List.drop_drop] using run816)
  obtain ⟨s826, run821⟩ := SparseRms.At821.execute rest s821
  have p826 := concatenate_prefix (body := suffix) (offset := 10) (count := 5) p821
    (by simpa only [suffix, List.drop_drop] using run821)
  obtain ⟨s831, run826, word826⟩ := SparseRms.At826.execute rest s826
    (keep_at_zero (xs := suffix) (start := 10) (count := 5) p821 p826 _ (by decide +kernel) word816)
  have p831 := concatenate_prefix (body := suffix) (offset := 15) (count := 5) p826
    (by simpa only [suffix, List.drop_drop] using run826)
  obtain ⟨s837, run831⟩ := SparseRms.At831.execute rest s831
  have p837 := concatenate_prefix (body := suffix) (offset := 20) (count := 6) p831
    (by simpa only [suffix, List.drop_drop] using run831)
  obtain ⟨s842, run837⟩ := SparseRms.At837.execute rest s837
  have p842 := concatenate_prefix (body := suffix) (offset := 26) (count := 5) p837
    (by simpa only [suffix, List.drop_drop] using run837)
  obtain ⟨s847, run842⟩ := SparseRms.At842.execute rest s842
  have p847 := concatenate_prefix (body := suffix) (offset := 31) (count := 5) p842
    (by simpa only [suffix, List.drop_drop] using run842)
  obtain ⟨s852, run847⟩ := SparseRms.At847.execute rest s847
  have p852 := concatenate_prefix (body := suffix) (offset := 36) (count := 5) p847
    (by simpa only [suffix, List.drop_drop] using run847)
  obtain ⟨s857, run852⟩ := SparseRms.At852.execute rest s852
  have p857 := concatenate_prefix (body := suffix) (offset := 41) (count := 5) p852
    (by simpa only [suffix, List.drop_drop] using run852)
  obtain ⟨s862, run857⟩ := SparseRms.At857.execute rest s857
  have p862 := concatenate_prefix (body := suffix) (offset := 46) (count := 5) p857
    (by simpa only [suffix, List.drop_drop] using run857)
  obtain ⟨s867, run862⟩ := SparseRms.At862.execute rest s862
  have p867 := concatenate_prefix (body := suffix) (offset := 51) (count := 5) p862
    (by simpa only [suffix, List.drop_drop] using run862)
  obtain ⟨s872, run867⟩ := SparseRms.At867.execute rest s867
  have p872 := concatenate_prefix (body := suffix) (offset := 56) (count := 5) p867
    (by simpa only [suffix, List.drop_drop] using run867)
  obtain ⟨s877, run872, word872⟩ := SparseRms.At872.execute rest s872
    (keep_at_zero (xs := suffix) (start := 20) (count := 41) p831 p872 _ (by decide +kernel) word826)
  have p877 := concatenate_prefix (body := suffix) (offset := 61) (count := 5) p872
    (by simpa only [suffix, List.drop_drop] using run872)
  obtain ⟨s882, run877, word877⟩ := SparseRms.At877.execute rest s877
    word872
  have p882 := concatenate_prefix (body := suffix) (offset := 66) (count := 5) p877
    (by simpa only [suffix, List.drop_drop] using run877)
  obtain ⟨s887, run882, word882⟩ := SparseKeyPack.execute rest s882
    word877
  have p887 := concatenate_prefix (body := suffix) (offset := 71) (count := 5) p882
    (by simpa only [suffix, List.drop_drop] using run882)
  obtain ⟨s895, run887, word887⟩ := SparseKeyInputDot.execute rest s887
    word882
  have p895 := concatenate_prefix (body := suffix) (offset := 76) (count := 8) p887
    (by simpa only [suffix, List.drop_drop] using run887)
  exact ⟨s895, Key.transfer _ s811 s895 p895, word887⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseNaNKeyPath
