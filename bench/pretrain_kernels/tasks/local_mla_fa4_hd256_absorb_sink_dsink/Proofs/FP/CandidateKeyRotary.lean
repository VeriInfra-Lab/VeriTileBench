import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateKeyRotary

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
private abbrev modelFor : Algebra Word → Algebra Word := fun rest => model (witnessRest (withKeyWidth rest))
private abbrev donor := Kernels.original.surfaceBody
private abbrev candidate := Kernels.candidate.surfaceBody
private abbrev oldBlock (start count : Nat) := (donor.drop (248 + start)).take count
private abbrev newBlock (start count : Nat) := (candidate.drop (231 + start)).take count

private def registerSwaps : List (RegName × RegName) :=
  [("r47_value", "r44_value"),
   ("r47_z", "r44_z"),
   ("r48_value", "r45_value"),
   ("r48_z", "r45_z"),
   ("r49_value", "r46_value"),
   ("r49_z", "r46_z"),
   ("r50_value", "r47_value"),
   ("r50_z", "r47_z"),
   ("r51_value", "r48_value"),
   ("r51_z", "r48_z"),
   ("r52_value", "r49_value"),
   ("r52_z", "r49_z"),
   ("r53_value", "r50_value"),
   ("r53_z", "r50_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vadd_5", "candidate_vadd_5"),
   ("vcat_1", "candidate_vcat_1"),
   ("vmm_2", "candidate_vmm_2"),
   ("vmul_16", "candidate_vmul_16"),
   ("vmul_17", "candidate_vmul_17"),
   ("vmul_18", "candidate_vmul_18"),
   ("vmul_19", "candidate_vmul_19"),
   ("vsub_1", "candidate_vsub_1")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vadd_5", "vcat_1", "vmm_2", "vmul_16", "vmul_17",
   "vmul_18", "vmul_19", "vsub_1"]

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
    (latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (modelFor rest) limits (newBlock 0 35) s t ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  have latentSource : MemoryAs seed "vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))) :=
    source_memory (names := names) (source := "vmm_2") (by decide +kernel) latent
  obtain ⟨t, ran, word⟩ := ReferenceKeyRotary.execute rest seed latentSource
  have safe := trace (modelFor rest) limits (sourceBounds names limits) _ (bounded _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (modelFor rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vcat_1") (by decide +kernel) word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateKeyRotary
