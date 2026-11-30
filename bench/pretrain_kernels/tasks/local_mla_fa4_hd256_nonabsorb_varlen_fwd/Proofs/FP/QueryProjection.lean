import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryHeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev oldBody := Kernels.original.surfaceBody
private abbrev newBody := Kernels.candidate.surfaceBody

private def swaps {α : Type} (pairs : List (α × α)) : List (α × α) :=
  pairs ++ pairs.map Prod.swap

private def registers : List (RegName × RegName) := swaps
  [("r38_row", "r47_row"), ("r38_col", "r47_col"), ("r38_lane", "r47_lane"),
   ("r38_left", "r47_left"), ("r38_right", "r47_right"), ("r38_value", "r47_value")]

private def regions : List (RegionName × RegionName) := swaps
  [("candidate_vto_copy_19", "vto_copy_19"), ("candidate_vto_copy_2", "vto_copy_2"),
   ("candidate_vmm_1", "vmm_1")]

private def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev oldDot := (oldBody.drop 231).take 8
private abbrev newDot := (newBody.drop 193).take 8

private theorem binding : ProgramCorrespondence names newDot oldDot := by
  prove_gradient_correspondence

private theorem cap (r : RegionName)
    (read : r ∈ (["candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vmm_1"] : List RegionName)) :
    limits r = sourceBounds names limits r := by
  have check : (["candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vmm_1"] :
      List RegionName).all (fun port => decide (limits port = sourceBounds names limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check r read)

attribute [local irreducible] Transfers in
private theorem bounds (M : Algebra Word) : Transfers M limits (sourceBounds names limits) newDot := by
  prove_bound_transfer cap

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {val : Nat → Cell Word}
    (run : Trace M limits code s t) (untouched : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n val) : MemoryAs t r n val :=
  fun i inside => (preserved M r i code untouched s t run.ran).trans (data i inside)

abbrev weights (i : Nat) := bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16)
abbrev values (i : Nat) := bf (headLane Bool.true (decide (i % 256 = 0)))

attribute [local irreducible] relabel names in
theorem referenceDot (rest : Algebra Word) (s : State Word)
    (data : MemoryAs s "vto_copy_19" 32768 (fun _ => bf one16))
    (coefficients : MemoryAs s "vto_copy_2" 524288 weights) :
    ∃ t, Trace (backend rest) limits oldDot s t ∧ MemoryAs t "vmm_1" 262144 values := by
  obtain ⟨t, run, _, words⟩ := QueryHeadProjection.execute (primitive rest) limits (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) data)
    (source_memory (names := names) (by decide +kernel) coefficients)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, binding.transfer_trace (backend rest) limits s t run.ran
    (trace _ limits (sourceBounds names limits) _ (bounds _) _ run.safe),
    target_memory (names := names) (by decide +kernel) words⟩

theorem original (rest : Algebra Word) (s : State Word) (data : ProjectionPrefix.Prepared "" s) :
    ∃ t, Trace (backend rest) limits ((oldBody.drop 182).take 57) s t ∧
      MemoryAs t "vmm_1" 262144 values := by
  obtain ⟨a, norm, normalized⟩ := QueryNormalization.reference rest s data
  obtain ⟨t, dot, words⟩ := referenceDot rest a normalized (keep norm (by decide +kernel) data.queryHeads)
  have layout : ((oldBody.drop 182).take 49) ++ oldDot = (oldBody.drop 182).take 57 := rfl
  exact ⟨t, layout ▸ norm.concat dot, words⟩

theorem candidate (rest : Algebra Word) (s : State Word)
    (data : ProjectionPrefix.Prepared "candidate_" s) :
    ∃ t, Trace (backend rest) limits ((newBody.drop 144).take 57) s t ∧
      MemoryAs t "candidate_vmm_1" 262144 values := by
  obtain ⟨a, norm, normalized⟩ := QueryNormalization.candidate rest s data
  obtain ⟨t, dot, _, words⟩ := QueryHeadProjection.execute (primitive rest) limits a normalized
    (keep norm (by decide +kernel) data.queryHeads) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have layout : ((newBody.drop 144).take 49) ++ newDot = (newBody.drop 144).take 57 := rfl
  exact ⟨t, layout ▸ norm.concat dot, words⟩

#axiomsClean binding
#axiomsClean bounds
#axiomsClean referenceDot
#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryProjection

