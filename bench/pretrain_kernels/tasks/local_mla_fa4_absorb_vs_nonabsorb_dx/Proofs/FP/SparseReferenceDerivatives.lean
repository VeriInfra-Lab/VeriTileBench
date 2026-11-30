import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.ReferenceSparseForwardSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseTraceSlice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceProbabilityAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceKeyDots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceDerivatives

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad
open SparseOverflowReferenceDots (Half)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
attribute [local irreducible] relabel Transfers

private abbrev before := ReferenceSparseForwardSource.donor
private abbrev body := local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original.surfaceBody
private abbrev former := ReferenceSparseForwardSource.former
private abbrev limits := local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (a : List ComputeStmt) (start count : Nat) := (a.drop start).take count

private def registers : List (RegName × RegName) :=
  [("r86_z", "r89_z"), ("r86_value", "r89_value"), ("r87_z", "r90_z"), ("r87_lane", "r90_lane"), ("r87_row_values", "r90_row_values"), ("r87_row_grad", "r90_row_grad"), ("r87_weighted", "r90_weighted"), ("r87_dot_grad", "r90_dot_grad"), ("r87_value", "r90_value"), ("r88_z", "r91_z"), ("r88_value", "r91_value"), ("r89_z", "r92_z"), ("r89_value", "r92_value"), ("r90_row", "r93_row"), ("r90_col", "r93_col"), ("r90_lane", "r93_lane"), ("r90_group", "r93_group"), ("r90_left", "r93_left"), ("r90_right", "r93_right"), ("r90_value", "r93_value"), ("r92_value", "r86_value"), ("r92_z", "r86_z"), ("r90_dot_grad", "r87_dot_grad"), ("r93_lane", "r87_lane"), ("r90_row_grad", "r87_row_grad"), ("r90_row_values", "r87_row_values"), ("r93_value", "r87_value"), ("r90_weighted", "r87_weighted"), ("r90_z", "r87_z"), ("r91_value", "r88_value"), ("r91_z", "r88_z"), ("r93_col", "r90_col"), ("r93_group", "r90_group"), ("r93_left", "r90_left"), ("r93_right", "r90_right"), ("r93_row", "r90_row")]

private def regions : List (RegionName × RegionName) :=
  [("vbmm_10", "vbmm_11"), ("vto_copy_21", "vto_copy_20"), ("vbmm_11", "vbmm_12"), ("vbmm_12", "vbmm_10"), ("vto_copy_20", "vto_copy_21")]

private def ports : List RegionName :=
  ["vbmm_10", "vto_copy_29", "vsoftmax", "vsoftmax_backward_data_1", "vgt", "vmasked_fill_5", "vmul_22", "vto_copy_21", "vbmm_11"]

private def earlyNames : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem earlyCapacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds earlyNames limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds earlyNames limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem earlyBinding : ProgramCorrespondence earlyNames (slice before 446 29) (slice body 460 29) := by
  prove_gradient_correspondence

private theorem earlyBounds (M : Algebra Word) :
    Transfers M former (sourceBounds earlyNames limits) (slice before 446 29) := by
  prove_bound_transfer earlyCapacity

private def oldHalf : Half → SparseReferenceValueDots.Half
  | .later => .later
  | .earlier => .earlier

def offset : Half → Nat
  | .later => 394
  | .earlier => 460

def probability : Half → RegionName
  | .later => "vsoftmax_1"
  | .earlier => "vsoftmax"

def query : Half → RegionName
  | .later => "vto_copy_23"
  | .earlier => "vto_copy_20"

def dScore : Half → RegionName
  | .later => "vmul_21"
  | .earlier => "vmul_22"

def dKey : Half → RegionName
  | .later => "vbmm_8"
  | .earlier => "vbmm_12"

private def names : Half → Renaming
  | .later => ReferenceSparseForwardSource.names
  | .earlier => earlyNames

private theorem carry {M : Algebra Word} {bounds : RegionName → Nat} {src : List ComputeStmt} {a b : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M bounds src a b)
    (frame : src.all (avoids r) = Bool.true) (data : MemoryAs a r n f) : MemoryAs b r n f :=
  fun i hi => (preserved M r i _ frame a b ran.ran).trans (data i hi)

private theorem old_layout (half : SparseReferenceValueDots.Half) :
    slice before (SparseReferenceProbabilityAdjoint.first half) 25 ++
      slice before (SparseReferenceKeyDots.start half) 4 =
      slice before (SparseReferenceProbabilityAdjoint.first half) 29 := by cases half <;> rfl

theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (dP : MemoryAs s (SparseOverflowReferenceScores.output half) 131072 (fun _ => bf plus16))
    (p : MemoryAs s (probability half) 131072 SparseStableSoftmax.probabilityWord)
    (q : SparseReferenceLogits.WideQuery s (query half)) :
    ∃ t, Trace (SparseQueryPrefix.backend rest) limits (slice body (offset half) 29) s t ∧
      MemoryAs t (dScore half) 131072 (fun _ => fp zero32) ∧ MemoryAs t (dKey half) 196608 (fun _ => fp zero32) := by
  let map := names half
  let source := relabel map.symm s
  have g : MemoryAs source (SparseReferenceProbabilityAdjoint.firstInput (oldHalf half)) 131072 (fun _ => bf plus16) :=
    source_memory (names := map) (by cases half <;> decide +kernel) dP
  have prob : MemoryAs source (SparseReferenceProbabilityAdjoint.probabilities (oldHalf half)) 131072 SparseStableSoftmax.probabilityWord :=
    source_memory (names := map) (by cases half <;> decide +kernel) p
  have q' : SparseReferenceLogits.WideQuery source (SparseReferenceKeyDots.query (oldHalf half)) :=
    source_memory (names := map) (by cases half <;> decide +kernel) q
  obtain ⟨a, sm, ds⟩ := SparseReferenceProbabilityAdjoint.forward rest (oldHalf half) source g prob
  have delta : MemoryAs a (SparseReferenceKeyDots.delta (oldHalf half)) 131072 (fun _ => fp zero32) := by
    cases half <;> exact ds
  obtain ⟨t, dot, dk⟩ := SparseReferenceKeyDots.execute (witnessRest (withKeyWidth rest)) (oldHalf half) a
    (carry sm (by cases half <;> decide +kernel) q') delta
  have raw := pin (sm.concat dot) (old_layout (oldHalf half))
  have actual : Trace (SparseQueryPrefix.backend rest) limits (slice body (offset half) 29) s (relabel map t) := by
    cases half
    · exact SparseTraceSlice.transfer _ ReferenceSparseForwardSource.binding (ReferenceSparseForwardSource.bounded _)
        314 29 s t raw
    · exact SparseTraceSlice.transfer _ earlyBinding (earlyBounds _) 0 29 s t raw
  exact ⟨relabel map t, actual,
    target_memory (names := map) (by cases half <;> decide +kernel) (carry dot (by cases half <;> decide +kernel) delta),
    target_memory (names := map) (by cases half <;> decide +kernel) dk⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceDerivatives
