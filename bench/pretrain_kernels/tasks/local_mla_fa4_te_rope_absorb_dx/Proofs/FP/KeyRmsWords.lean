import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientTail
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRmsWords
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_hd256_absorb_dx.CandidateFrontSource (targetBody)
open local_mla_fa4_absorb_dx.CandidateRmsSource (former slice)
open local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient (stitch keep)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000
private abbrev machine := GradientModel.candidate
theorem execute (rest : Algebra Word) (s : State Word)
    (keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent))
    (keyInput : MemoryAs s "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32))
    (keyNorm : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)) (grad : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) former (slice targetBody 811 71) s t ∧
      MemoryAs t "candidate_vto_copy_53" 131072 (fun _ => bf plus16) := by
  obtain ⟨s816, run811, w811⟩ := CandidateRms.Stage811.execute rest s
    grad
  obtain ⟨s821, run816, w816⟩ := CandidateRms.Stage816.execute rest s816
    w811 (keep run811 (by decide +kernel) keyGain)
  have through821 := stitch 811 5 5 run811 run816
  obtain ⟨s826, run821, w821⟩ := CandidateRms.Stage821.execute rest s821
    w816 (keep through821 (by decide +kernel) keyInput)
  have through826 := stitch 811 10 5 through821 run821
  obtain ⟨s831, run826, w826⟩ := CandidateRms.Stage826.execute rest s826
    (keep run821 (by decide +kernel) w816) (keep through826 (by decide +kernel) keyNorm)
  have through831 := stitch 811 15 5 through826 run826
  obtain ⟨s837, run831, w831⟩ := CandidateRms.Stage831.execute rest s831
    (keep run826 (by decide +kernel) w821)
  have through837 := stitch 811 20 6 through831 run831
  obtain ⟨s842, run837, w837⟩ := CandidateRms.Stage837.execute rest s837
    (keep through837 (by decide +kernel) keyNorm)
  have through842 := stitch 811 26 5 through837 run837
  obtain ⟨s847, run842, w842⟩ := CandidateRms.Stage842.execute rest s842
    (keep run837 (by decide +kernel) w831)
  have through847 := stitch 811 31 5 through842 run842
  obtain ⟨s852, run847, w847⟩ := CandidateRms.Stage847.execute rest s847
    w842 (keep run842 (by decide +kernel) w837)
  have through852 := stitch 811 36 5 through847 run847
  obtain ⟨s857, run852, w852⟩ := CandidateRms.Stage852.execute rest s852
    w847
  have through857 := stitch 811 41 5 through852 run852
  obtain ⟨s862, run857, w857⟩ := CandidateRms.Stage857.execute rest s857
    (keep through857 (by decide +kernel) keyInput)
  have through862 := stitch 811 46 5 through857 run857
  obtain ⟨s867, run862, w862⟩ := CandidateRms.Stage862.execute rest s862
    w857
  have through867 := stitch 811 51 5 through862 run862
  obtain ⟨s872, run867, w867⟩ := CandidateRms.Stage867.execute rest s867
    (keep (run857.concat run862) (by decide +kernel) w852) w862
  have through872 := stitch 811 56 5 through867 run867
  obtain ⟨s877, run872, w872⟩ := CandidateRms.Stage872.execute rest s872
    (keep (run831.concat (run837.concat (run842.concat (run847.concat (run852.concat (run857.concat (run862.concat run867))))))) (by decide +kernel) w826) w867
  have through877 := stitch 811 61 5 through872 run872
  obtain ⟨s882, run877, w877⟩ := CandidateRms.Stage877.execute rest s877
    w872
  have through882 := stitch 811 66 5 through877 run877
  exact ⟨s882, through882, w877⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRmsWords
