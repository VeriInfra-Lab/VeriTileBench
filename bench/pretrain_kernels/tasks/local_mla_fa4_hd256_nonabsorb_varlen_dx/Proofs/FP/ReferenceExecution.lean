import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Matrix.SecondHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Matrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.HeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.SumInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.StoreOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceHeadReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceQueryFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.KeyRmsReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.KeyRmsSource.Rms
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.KeyRmsSource.InputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice526
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice556
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice496
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBridge.Pointwise.Slice466
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp arithmetic)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_varlen_dx.ReferenceTailDense (HasBf16Sums)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend (geometricInput)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open ReferenceProbabilities (machine)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 24500000
private abbrev body := Kernels.original.surfaceBody
private abbrev bounds := WitnessInput.bounds
private abbrev part (i n : Nat) := (body.drop i).take n
private abbrev nan := bf (FP.Value.qNaN .bf16)
private theorem carry {M : Algebra Word} {s t : State Word} {code : List ComputeStmt} {r : RegionName}
    (ran : Trace M bounds code s t) (old : s.mem r 0 = nan) (free : code.all (avoids r) = Bool.true) :
    t.mem r 0 = nan := (preserved M r 0 code free s t ran.ran).trans old

private theorem rotate (rest : Algebra Word) (s : State Word)
    (sums : HasBf16Sums (arithmetic (primitive rest))) (input : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) bounds (part 456 120) s t ∧ t.mem "vcat_8" 0 = nan := by
  let g := primitive rest
  obtain ⟨s460,t456⟩ := ReferenceBridge.Matrix.SecondHead.At456.execute g s
  obtain ⟨s466, sum⟩ := ReferenceHeadReduction.trace92 (arithmetic g) sums 8192 s460 bounds
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have t460 : Trace (backend rest) bounds (part 460 6) s460 s466 := by
    change Trace (backend rest) bounds ((Kernels.original.surfaceBody.drop 460).take 6) s460 s466
    rw [← ReferenceHeadReduction.width92_exact, ← local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra.model_compatible rest]
    exact sum
  obtain ⟨s471,t466⟩ := ReferenceBridge.Pointwise.Slice466.At466.execute g s466
  obtain ⟨s476,t471⟩ := ReferenceBridge.Pointwise.Slice466.At471.execute g s471
  obtain ⟨s481,t476⟩ := ReferenceBridge.Pointwise.Slice466.At476.execute g s476
  obtain ⟨s486,t481⟩ := ReferenceBridge.Pointwise.Slice466.At481.execute g s481
  obtain ⟨s491,t486⟩ := ReferenceBridge.Pointwise.Slice466.At486.execute g s486
  obtain ⟨s496,t491⟩ := ReferenceBridge.Pointwise.Slice466.At491.execute g s491
  obtain ⟨s501,t496⟩ := ReferenceBridge.Pointwise.Slice496.At496.execute g s496
  obtain ⟨s506,t501⟩ := ReferenceBridge.Pointwise.Slice496.At501.execute g s501
  obtain ⟨s511,t506⟩ := ReferenceBridge.Pointwise.Slice496.At506.execute g s506
  obtain ⟨s516,t511⟩ := ReferenceBridge.Pointwise.Slice496.At511.execute g s511
  obtain ⟨s521,t516⟩ := ReferenceBridge.Pointwise.Slice496.At516.execute g s516
  obtain ⟨s526,t521⟩ := ReferenceBridge.Pointwise.Slice496.At521.execute g s521
  obtain ⟨s531,t526⟩ := ReferenceBridge.Pointwise.Slice526.At526.execute g s526
  obtain ⟨s536,t531⟩ := ReferenceBridge.Pointwise.Slice526.At531.execute g s531
  obtain ⟨s541,t536⟩ := ReferenceBridge.Pointwise.Slice526.At536.execute g s536
  obtain ⟨s546,t541⟩ := ReferenceBridge.Pointwise.Slice526.At541.execute g s541
  obtain ⟨s551,t546⟩ := ReferenceBridge.Pointwise.Slice526.At546.execute g s546
  obtain ⟨s556,t551⟩ := ReferenceBridge.Pointwise.Slice526.At551.execute g s551
  obtain ⟨s561,t556⟩ := ReferenceBridge.Pointwise.Slice556.At556.execute g s556
  obtain ⟨s566,t561⟩ := ReferenceBridge.Pointwise.Slice556.At561.execute g s561
  obtain ⟨s571,t566⟩ := ReferenceBridge.Pointwise.Slice556.At566.execute g s566
  obtain ⟨s576,t571⟩ := ReferenceBridge.Pointwise.Slice556.At571.execute g s571
  have earlier := t456.concat (t460.concat (t466.concat (t471.concat (t476.concat (t481.concat (t486.concat (t491.concat (t496.concat (t501.concat (t506.concat (t511.concat (t516.concat (t521.concat (t526.concat (t531.concat (t536.concat (t541.concat (t546.concat (t551.concat (t556.concat (t561)))))))))))))))))))))
  have packed := ReferenceDense.HeadPack.observe rest s566 s571 t566.ran (carry earlier input (by decide +kernel))
  exact ⟨s576, pin (earlier.concat (t566.concat t571)) (by rfl), carry t571 packed (by decide +kernel)⟩

private theorem key (rest : Algebra Word) (s : State Word) (input : s.mem "vcat_8" 0 = nan) :
    ∃ t, Trace (backend rest) bounds (part 576 92) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a,project,head⟩ := ReferenceMatrix.KeyHead.execute rest s input
  let n := KeyRmsSource.names
  have before : (relabel n.symm a).mem "vmm_6" 0 = nan := by
    change a.mem (n.regions "vmm_6") 0 = nan
    rw [show n.regions "vmm_6" = "vmm_6" by decide +kernel]
    exact head
  obtain ⟨t, prior, obs⟩ := KeyRmsReadback.execute rest _ before
  open KeyRmsSource in
    have run := transfer (backend rest) _ _ a t (join Rms.correspondence InputDot.correspondence)
      (FP.AbsorbCandidateBounds.append (Rms.bounded _) (InputDot.bounded _)) (pin prior (by rfl))
    have cell := relabel_mem n t "vmm_7" 0
    rw [show n.regions "vmm_7" = "vmm_7" by decide +kernel] at cell
    exact ⟨_, pin (project.concat run) (by rfl), cell.trans obs⟩

private theorem finish (rest : Algebra Word) (s : State Word) (known : s.mem "vmm_7" 0 = nan) :
    ∃ t, Trace (backend rest) bounds (part 668 96) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, mat⟩ := ReferenceBridge.Matrix.QueryHead.At668.execute (primitive rest) s
  obtain ⟨b, norm⟩ := ReferenceQueryFinish.queryGradient rest a
  obtain ⟨t, write⟩ := ReferenceQueryFinish.writeback rest b
  have splitWrite : Trace (backend rest) bounds (part 755 5 ++ part 760 4) b t := pin write (by rfl)
  obtain ⟨c, add, final⟩ := split splitWrite
  have word := ReferenceDense.SumInputs.observe rest b c add.ran (carry (mat.concat norm) known (by decide +kernel))
  exact ⟨t, pin (mat.concat (norm.concat write)) (by rfl), ReferenceDense.StoreOutput.observe rest c t final.ran word⟩

theorem execute (rest : Algebra Word) (job : Invocation Word)
    (sums : HasBf16Sums (arithmetic (primitive (geometricInput rest)))) :
    ∃ t, Trace (machine rest) bounds body (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = nan := by
  let g := geometricInput rest
  obtain ⟨a, forward, data⟩ := ReferenceScores.execute rest _ (WitnessInput.parameters job)
  obtain ⟨b, adjoints, grad⟩ := ReferenceAdjoints.execute g a (data 0 (by decide))
  obtain ⟨c, rotated, packed⟩ := rotate g b sums grad
  obtain ⟨e, projected, keyWord⟩ := key g c packed
  obtain ⟨t, tail, word⟩ := finish g e keyWord
  exact ⟨t, pin (forward.concat (adjoints.concat (rotated.concat (projected.concat tail)))) (by rfl), word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceExecution
