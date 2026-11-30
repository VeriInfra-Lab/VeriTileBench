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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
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

structure Gradients (s : State Word) : Prop where
  heads : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vadd_19" 16384 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_11" 393216 (fun _ => bf plus16)

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem key_normalization (rest : Algebra Word) (s : State Word)
    (saved : Saved s) (grad : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) former (slice targetBody 811 71) s t ∧
      MemoryAs t "candidate_vto_copy_53" 131072 (fun _ => bf plus16) := by
  obtain ⟨s816, run811, w811⟩ := CandidateRms.Stage811.execute rest s
    grad
  obtain ⟨s821, run816, w816⟩ := CandidateRms.Stage816.execute rest s816
    w811 (keep run811 (by decide +kernel) saved.keyGain)
  have through821 := stitch 811 5 5 run811 run816
  obtain ⟨s826, run821, w821⟩ := CandidateRms.Stage821.execute rest s821
    w816 (keep through821 (by decide +kernel) saved.keyInput)
  have through826 := stitch 811 10 5 through821 run821
  obtain ⟨s831, run826, w826⟩ := CandidateRms.Stage826.execute rest s826
    (keep run821 (by decide +kernel) w816) (keep through826 (by decide +kernel) saved.keyNorm)
  have through831 := stitch 811 15 5 through826 run826
  obtain ⟨s837, run831, w831⟩ := CandidateRms.Stage831.execute rest s831
    (keep run826 (by decide +kernel) w821)
  have through837 := stitch 811 20 6 through831 run831
  obtain ⟨s842, run837, w837⟩ := CandidateRms.Stage837.execute rest s837
    (keep through837 (by decide +kernel) saved.keyNorm)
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
    (keep through857 (by decide +kernel) saved.keyInput)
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


attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate Kernels.candidate in
private theorem key (rest : Algebra Word) (s : State Word) (saved : Saved s) (gradients : Gradients s) :
    ∃ t, Trace (machine rest) limits (slice body 811 84) s t ∧ t.mem "candidate_vmm_9" 0 = bf plus16 := by
  obtain ⟨a, normalization, normalized⟩ := key_normalization rest s saved gradients.heads
  obtain ⟨b, packing, packed⟩ := CandidateRms.Stage882.execute rest a normalized
    (keep normalization (by decide +kernel) gradients.key)
  have packedTrace := stitch 811 71 5 normalization packing
  obtain ⟨t, dot, found⟩ := local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromKey.execute rest b
    packed (keep packedTrace (by decide +kernel) saved.keyWeight)
  exact ⟨t, CandidateRmsSource.Key.transfer (machine rest) s t (stitch 811 76 8 packedTrace dot), found⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate Kernels.candidate in
private theorem query (rest : Algebra Word) (s : State Word) (saved : Saved s)
    (grad : MemoryAs s "candidate_vmm_10" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 903 79) s t ∧ t.mem "candidate_vmm_11" 0 = bf plus16 := by
  obtain ⟨a, normalization, normalized⟩ := query_normalization rest s saved grad
  obtain ⟨t, dot, found⟩ := local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromQuery.execute rest a
    normalized (keep normalization (by decide +kernel) saved.queryWeight)
  exact ⟨t, CandidateRmsSource.Query.transfer (machine rest) s t (stitch 903 71 8 normalization dot), found⟩

private theorem tailLayout :
    slice body 811 84 ++ (slice body 895 8 ++ (slice body 903 79 ++ slice body 982 9)) =
      body.drop 811 := rfl

private theorem outputLayout :
    donor.drop 982 = slice donor 982 9 := rfl

private theorem retained {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (walk : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (known : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i hi => (preserved M r i code frame s t walk.ran).trans (known i hi)

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (saved : Saved s) (gradients : Gradients s) :
    ∃ t, Trace (machine rest) limits (body.drop 811) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyTrace, keyWord⟩ := key rest s saved gradients
  obtain ⟨b, heads, grad⟩ := local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead.execute rest a
    (retained keyTrace (by decide +kernel) gradients.query)
    (retained keyTrace (by decide +kernel) saved.queryHeads)
  have throughHeads := keyTrace.concat heads
  have savedAfter : Saved b :=
    ⟨retained throughHeads (by decide +kernel) saved.queryInput, retained throughHeads (by decide +kernel) saved.queryNorm,
      retained throughHeads (by decide +kernel) saved.keyInput, retained throughHeads (by decide +kernel) saved.keyNorm,
      retained throughHeads (by decide +kernel) saved.queryGain, retained throughHeads (by decide +kernel) saved.keyGain,
      retained throughHeads (by decide +kernel) saved.queryWeight, retained throughHeads (by decide +kernel) saved.queryHeads,
      retained throughHeads (by decide +kernel) saved.keyWeight⟩
  obtain ⟨c, queryTrace, queryWord⟩ := query rest b savedAfter grad
  have left := (preserved (machine rest) "candidate_vmm_9" 0 _ (by decide +kernel) a c
    (heads.concat queryTrace).ran).trans keyWord
  obtain ⟨t, write, found⟩ := OutputStore.candidate (Arithmetic.withBf16Negate (GradientModel.withLiterals rest)) c
    left queryWord
  have observed : Trace (machine rest) former (donor.drop 982) c t :=
    Eq.mpr (congrArg (fun engine => Trace engine former (donor.drop 982) c t)
      (BackendAgreement.gradient_model rest)) write
  have out := CandidateRmsSource.Write.transfer (machine rest) c t (pin observed outputLayout)
  exact ⟨t, pin (keyTrace.concat (heads.concat (queryTrace.concat out))) tailLayout, found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientTail
