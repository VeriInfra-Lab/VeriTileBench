import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateGradientTail
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.NormalizationReplay
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (fp)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateFrontSource (targetBody limits slice)
open CandidateRotaryGradient (stitch keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

private abbrev machine := GradientModel.candidate

theorem execute (rest : Algebra Word) (s : State Word)
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf FP.NonAbsorbWideScore.one16))
    (raw : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp FP.NonAbsorbWideScore.sixteen32))
    (inverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp FP.NonAbsorbWideScore.inverse16)) (grad : MemoryAs s "candidate_vmm_10" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 903 71) s t ∧
      MemoryAs t "candidate_vto_copy_55" 65536 (fun _ => bf plus16) := by
  obtain ⟨s908, run903, w903⟩ := CandidateRms.Stage903.execute rest s
    grad
  obtain ⟨s913, run908, w908⟩ := CandidateRms.Stage908.execute rest s908
    w903 (keep run903 (by decide +kernel) gain)
  have through913 := stitch 903 5 5 run903 run908
  obtain ⟨s918, run913, w913⟩ := CandidateRms.Stage913.execute rest s913
    w908 (keep through913 (by decide +kernel) raw)
  have through918 := stitch 903 10 5 through913 run913
  obtain ⟨s923, run918, w918⟩ := CandidateRms.Stage918.execute rest s918
    (keep run913 (by decide +kernel) w908) (keep through918 (by decide +kernel) inverse)
  have through923 := stitch 903 15 5 through918 run918
  obtain ⟨s929, run923, w923⟩ := CandidateRms.Stage923.execute rest s923
    (keep run918 (by decide +kernel) w913)
  have through929 := stitch 903 20 6 through923 run923
  obtain ⟨s934, run929, w929⟩ := CandidateRms.Stage929.execute rest s929
    (keep through929 (by decide +kernel) inverse)
  have through934 := stitch 903 26 5 through929 run929
  obtain ⟨s939, run934, w934⟩ := CandidateRms.Stage934.execute rest s934
    (keep run929 (by decide +kernel) w923)
  have through939 := stitch 903 31 5 through934 run934
  obtain ⟨s944, run939, w939⟩ := CandidateRms.Stage939.execute rest s939
    w934 (keep run934 (by decide +kernel) w929)
  have through944 := stitch 903 36 5 through939 run939
  obtain ⟨s949, run944, w944⟩ := CandidateRms.Stage944.execute rest s944
    w939
  have through949 := stitch 903 41 5 through944 run944
  obtain ⟨s954, run949, w949⟩ := CandidateRms.Stage949.execute rest s949
    (keep through949 (by decide +kernel) raw)
  have through954 := stitch 903 46 5 through949 run949
  obtain ⟨s959, run954, w954⟩ := CandidateRms.Stage954.execute rest s954
    w949
  have through959 := stitch 903 51 5 through954 run954
  obtain ⟨s964, run959, w959⟩ := CandidateRms.Stage959.execute rest s959
    (keep (run949.concat run954) (by decide +kernel) w944) w954
  have through964 := stitch 903 56 5 through959 run959
  obtain ⟨s969, run964, w964⟩ := CandidateRms.Stage964.execute rest s964
    (keep (run923.concat (run929.concat (run934.concat (run939.concat (run944.concat (run949.concat (run954.concat run959))))))) (by decide +kernel) w918) w959
  have through969 := stitch 903 61 5 through964 run964
  obtain ⟨s974, run969, w969⟩ := CandidateRms.Stage969.execute rest s969
    w964
  have through974 := stitch 903 66 5 through969 run969
  exact ⟨s974, through974, w969⟩


#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.NormalizationReplay
