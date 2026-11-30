import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRotaryGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateMatrix.InputFromQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.KeyProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.KeyReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.KeyCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.KeyNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.JoinKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.QueryProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.QueryReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.QueryCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.QueryNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSavedState
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateMatrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateQueryTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_hd256_absorb_dx.CandidateFrontSource (targetBody)
open CandidateRmsSource (body donor former limits slice)
open CandidateSavedState (Saved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient (stitch keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000


abbrev machine := GradientModel.candidate

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem query_normalization (rest : Algebra Word) (s : State Word)
    (saved : Saved s) (grad : MemoryAs s "candidate_vmm_10" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) former (slice targetBody 903 71) s t ∧
      MemoryAs t "candidate_vto_copy_55" 65536 (fun _ => bf plus16) := by
  obtain ⟨s908, run903, w903⟩ := CandidateRms.Stage903.execute rest s
    grad
  obtain ⟨s913, run908, w908⟩ := CandidateRms.Stage908.execute rest s908
    w903 (keep run903 (by decide +kernel) saved.queryGain)
  have through913 := stitch 903 5 5 run903 run908
  obtain ⟨s918, run913, w913⟩ := CandidateRms.Stage913.execute rest s913
    w908 (keep through913 (by decide +kernel) saved.queryInput)
  have through918 := stitch 903 10 5 through913 run913
  obtain ⟨s923, run918, w918⟩ := CandidateRms.Stage918.execute rest s918
    (keep run913 (by decide +kernel) w908) (keep through918 (by decide +kernel) saved.queryNorm)
  have through923 := stitch 903 15 5 through918 run918
  obtain ⟨s929, run923, w923⟩ := CandidateRms.Stage923.execute rest s923
    (keep run918 (by decide +kernel) w913)
  have through929 := stitch 903 20 6 through923 run923
  obtain ⟨s934, run929, w929⟩ := CandidateRms.Stage929.execute rest s929
    (keep through929 (by decide +kernel) saved.queryNorm)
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
    (keep through949 (by decide +kernel) saved.queryInput)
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


attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem query (rest : Algebra Word) (s : State Word) (saved : Saved s)
    (grad : MemoryAs s "candidate_vmm_10" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 903 79) s t ∧ t.mem "candidate_vmm_11" 0 = bf plus16 := by
  obtain ⟨a, normalization, normalized⟩ := query_normalization rest s saved grad
  obtain ⟨t, dot, found⟩ := local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromQuery.execute rest a
    normalized (keep normalization (by decide +kernel) saved.queryWeight)
  exact ⟨t, CandidateRmsSource.Query.transfer (machine rest) s t (stitch 903 71 8 normalization dot), found⟩

private theorem retained {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (walk : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (known : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i hi => (preserved M r i code frame s t walk.ran).trans (known i hi)

theorem execute (rest : Algebra Word) (s : State Word) (saved : Saved s)
    (input : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 895 87) s t := by
  obtain ⟨b, heads, grad⟩ := local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead.execute rest s input saved.queryHeads
  have packed : Saved b :=
    ⟨retained heads (by decide +kernel) saved.queryInput,
      retained heads (by decide +kernel) saved.queryNorm,
      retained heads (by decide +kernel) saved.keyInput,
      retained heads (by decide +kernel) saved.keyNorm,
      retained heads (by decide +kernel) saved.queryGain,
      retained heads (by decide +kernel) saved.keyGain,
      retained heads (by decide +kernel) saved.queryWeight,
      retained heads (by decide +kernel) saved.queryHeads,
      retained heads (by decide +kernel) saved.keyWeight⟩
  obtain ⟨t, q, _⟩ := query rest b packed grad
  have layout : slice body 895 8 ++ slice body 903 79 = slice body 895 87 := by
    simp only [slice, List.take_add, List.drop_drop]
    rfl
  exact ⟨t, pin (heads.concat q) layout⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateQueryTail
