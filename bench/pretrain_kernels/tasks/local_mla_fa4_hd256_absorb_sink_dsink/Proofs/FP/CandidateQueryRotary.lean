import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceQueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateQueryRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf sixteen16 one16 queryWord initialLatent headLane model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev modelFor : Algebra Word → Algebra Word := SinkPreparation.model
private abbrev donor := Kernels.original.surfaceBody
private abbrev candidate := Kernels.candidate.surfaceBody
private abbrev oldBlock (start count : Nat) := (donor.drop (213 + start)).take count
private abbrev newBlock (start count : Nat) := (candidate.drop (196 + start)).take count

private def registerSwaps : List (RegName × RegName) :=
  [("r40_value", "r37_value"),
   ("r40_z", "r37_z"),
   ("r41_value", "r38_value"),
   ("r41_z", "r38_z"),
   ("r42_value", "r39_value"),
   ("r42_z", "r39_z"),
   ("r43_value", "r40_value"),
   ("r43_z", "r40_z"),
   ("r44_value", "r41_value"),
   ("r44_z", "r41_z"),
   ("r45_value", "r42_value"),
   ("r45_z", "r42_z"),
   ("r46_value", "r43_value"),
   ("r46_z", "r43_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vadd_4", "candidate_vadd_4"),
   ("vcat", "candidate_vcat"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmul_12", "candidate_vmul_12"),
   ("vmul_13", "candidate_vmul_13"),
   ("vmul_14", "candidate_vmul_14"),
   ("vmul_15", "candidate_vmul_15"),
   ("vsub", "candidate_vsub")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vadd_4", "vcat", "vmm_1", "vmul_12", "vmul_13",
   "vmul_14", "vmul_15", "vsub"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    limits r = sourceBounds names limits r := by
  have matching : ports.all (fun p => decide (limits p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem correspondence_append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem source0 :
    ProgramCorrespondence names (oldBlock 0 21) (newBlock 0 21) := by
  prove_register_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (oldBlock 0 21) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (oldBlock 21 14) (newBlock 21 14) := by
  prove_register_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (oldBlock 21 14) := by
  prove_bound_transfer capacity

private theorem old_layout : oldBlock 0 21 ++ (oldBlock 21 14) = oldBlock 0 35 := rfl

private theorem new_layout : newBlock 0 21 ++ (newBlock 21 14) = newBlock 0 35 := rfl

private theorem binding : ProgramCorrespondence names (oldBlock 0 35) (newBlock 0 35) :=
  old_layout ▸ new_layout ▸ correspondence_append source0 (source1)

private theorem bounded (M : Algebra Word) : Transfers M limits (sourceBounds names limits) (oldBlock 0 35) :=
  old_layout ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds0 M) ((bounds1 M))

attribute [local irreducible] relabel Kernels.candidate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (modelFor rest) limits (newBlock 0 35) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  have querySource : MemoryAs seed "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "vmm_1") (by decide +kernel) query
  obtain ⟨t, ran, word⟩ := ReferenceQueryRotary.execute rest seed querySource
  have safe := trace (modelFor rest) limits (sourceBounds names limits) _ (bounded _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (modelFor rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vcat") (by decide +kernel) word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateQueryRotary
