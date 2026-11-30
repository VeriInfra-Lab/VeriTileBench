import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateQuerySaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp initialLatent sixteen16 sixteen32 inverse16 tokens)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open local_mla_fa4_hd256_nonabsorb_sink_fwd.QueryNormalization

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := WitnessBounds.bounds
private abbrev dot : QueryDot.Layout := ⟨"r16", "candidate_vto_copy", "candidate_vmm"⟩
private abbrev widen : Widen.Layout := ⟨"r17", "candidate_vmm", "candidate_vto_copy_16"⟩
private abbrev square : Square.Layout := ⟨"r18", "candidate_vto_copy_16", "candidate_vpow_1"⟩
private abbrev mean : Mean.Layout := ⟨"r19", "candidate_vpow_1", "candidate_vmean"⟩
private abbrev addEpsilon : AddEpsilon.Layout := ⟨"r20", "candidate_vmean", "candidate_vadd_2"⟩
private abbrev reciprocalRoot : ReciprocalRoot.Layout := ⟨"r21", "candidate_vadd_2", "candidate_vrsqrt"⟩

private theorem source : ((QueryDot.code dot 256 256).surfaceBody ++
    ((Widen.code widen 65536).surfaceBody ++
      (Square.code square 65536).surfaceBody ++
      (Mean.code mean 256).surfaceBody ++
      (AddEpsilon.code addEpsilon 256).surfaceBody ++
      (ReciprocalRoot.code reciprocalRoot 256).surfaceBody)) = (body.drop 80).take 34 := rfl

attribute [local irreducible] Kernels.candidate Widen.run Square.run Mean.run
    AddEpsilon.run ReciprocalRoot.run in
theorem execute (rest : Algebra Word) (s : State Word) (input : MemoryAs s "input0" 131072 (fun i => bf (tokens i)))
    (projection : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))) :
    ∃ t, Trace (arithmetic rest) bounds ((body.drop 80).take 34) s t ∧
      MemoryAs t "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) ∧
      MemoryAs t "candidate_vrsqrt" 256 (fun _ => fp inverse16) := by
  let M := withBf16Sums (primitive (withKeyWidth rest))
  have weights : MemoryAs s dot.weights 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i hi
    simpa only [initialLatent, decide_eq_true_eq] using projection i hi
  obtain ⟨a, initial, _, product⟩ := QueryDot.execute dot M bounds s input weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let s0 := Widen.run widen M 65536 a
  have run0 : Trace (arithmetic rest) bounds (Widen.code widen 65536).surfaceBody a s0.val :=
    ⟨s0.property, Widen.safe widen M 65536 a bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data0 := Widen.words widen M 65536 a (Nat.le_refl _) product
  let s1 := Square.run square M 65536 s0.val
  have run1 : Trace (arithmetic rest) bounds (Square.code square 65536).surfaceBody s0.val s1.val :=
    ⟨s1.property, Square.safe square M 65536 s0.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data1 := Square.words square M 65536 s0.val (Nat.le_refl _) data0
  let s2 := Mean.run mean M 256 s1.val
  have run2 : Trace (arithmetic rest) bounds (Mean.code mean 256).surfaceBody s1.val s2.val :=
    ⟨s2.property, Mean.safe mean M 256 s1.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data2 := Mean.words mean M 256 s1.val (Nat.le_refl _) data1
  let s3 := AddEpsilon.run addEpsilon M 256 s2.val
  have run3 : Trace (arithmetic rest) bounds (AddEpsilon.code addEpsilon 256).surfaceBody s2.val s3.val :=
    ⟨s3.property, AddEpsilon.safe addEpsilon M 256 s2.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data3 := AddEpsilon.words addEpsilon M 256 s2.val (Nat.le_refl _) data2
  let s4 := ReciprocalRoot.run reciprocalRoot M 256 s3.val
  have run4 : Trace (arithmetic rest) bounds (ReciprocalRoot.code reciprocalRoot 256).surfaceBody s3.val s4.val :=
    ⟨s4.property, ReciprocalRoot.safe reciprocalRoot M 256 s3.val bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have data4 := ReciprocalRoot.words reciprocalRoot M 256 s3.val (Nat.le_refl _) data3

  have tail := run1.concat (run2.concat (run3.concat run4))
  have untouched : ((Square.code square 65536).surfaceBody ++
      (Mean.code mean 256).surfaceBody ++ (AddEpsilon.code addEpsilon 256).surfaceBody ++
        (ReciprocalRoot.code reciprocalRoot 256).surfaceBody).all
        (avoids "candidate_vto_copy_16") = Bool.true := by decide +kernel
  have retained : MemoryAs s4.val "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32) :=
    fun i hi => (preserved (arithmetic rest) "candidate_vto_copy_16" i _ untouched
      s0.val s4.val tail.ran).trans (data0 i hi)
  have allRan := (show Trace (arithmetic rest) bounds (QueryDot.code dot 256 256).surfaceBody s a from initial).concat
    (run0.concat tail)
  exact ⟨s4.val, pin allRan source, retained, data4⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateQuerySaved
