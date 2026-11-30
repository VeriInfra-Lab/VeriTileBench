import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceKeyAdjointWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceFirstDot

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open ReferenceFrontSource (slice targetBody limits)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3400000
attribute [local irreducible] Transfers

private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev donor := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds

private def registers : List (RegName × RegName) :=
  [("r71_row", "r67_row"), ("r71_col", "r67_col"), ("r71_lane", "r67_lane"),
   ("r71_group", "r67_group"), ("r71_left", "r67_left"), ("r71_right", "r67_right"), ("r71_value", "r67_value")]

private def names : Renaming :=
  ⟨registers.foldl (fun perm pair => perm.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    Equiv.swap ("vmul_21" : RegionName) "vmul_20"⟩

private theorem source :
    ProgramCorrespondence names (slice donor 379 4) (slice targetBody 359 4) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["vcat_2", "vmul_21", "vbmm_4"]

private theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true) r seen)

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 379 4) := by
  prove_bound_transfer capacity

private theorem read_input (s : State Word) : (relabel names.symm s).mem "vmul_21" 0 = s.mem "vmul_20" 0 := rfl

private theorem read_result (s : State Word) : (relabel names s).mem "vbmm_4" 0 = s.mem "vbmm_4" 0 := rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (word : s.mem "vmul_20" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 359 4) s t ∧ t.mem "vbmm_4" 0 = nan := by
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceKeyAdjointWord.execute
    (withBf16Sums (primitive (withKeyWidth rest))) (relabel names.symm s) ((read_input s).trans word)
  have safe := trace (arithmetic rest) former (sourceBounds names limits)
    (slice donor 379 4) (bounded (arithmetic rest)) _ ran.safe
  exact ⟨relabel names t,
    source.transfer_trace (arithmetic rest) limits s t ran.ran safe, (read_result t).trans observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceFirstDot
