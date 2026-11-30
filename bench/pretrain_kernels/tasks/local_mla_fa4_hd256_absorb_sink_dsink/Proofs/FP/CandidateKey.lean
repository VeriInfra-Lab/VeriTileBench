import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateKey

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
private abbrev oldBlock (start count : Nat) := (donor.drop (156 + start)).take count
private abbrev newBlock (start count : Nat) := (candidate.drop (147 + start)).take count

private def registerSwaps : List (RegName × RegName) :=
  [("r30_col", "r28_col"),
   ("r30_lane", "r28_lane"),
   ("r30_left", "r28_left"),
   ("r30_right", "r28_right"),
   ("r30_row", "r28_row"),
   ("r30_value", "r28_value"),
   ("r31_value", "r29_value"),
   ("r31_z", "r29_z"),
   ("r32_value", "r30_value"),
   ("r32_z", "r30_z"),
   ("r33_lane", "r31_lane"),
   ("r33_value", "r31_value"),
   ("r33_z", "r31_z"),
   ("r34_value", "r32_value"),
   ("r34_z", "r32_z"),
   ("r35_value", "r33_value"),
   ("r35_z", "r33_z"),
   ("r36_value", "r34_value"),
   ("r36_z", "r34_z"),
   ("r37_value", "r35_value"),
   ("r37_z", "r35_z"),
   ("r38_value", "r36_value"),
   ("r38_z", "r36_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vadd_3", "candidate_vadd_3"),
   ("vmean_1", "candidate_vmean_1"),
   ("vmm_2", "candidate_vmm_2"),
   ("vmul_10", "candidate_vmul_10"),
   ("vmul_11", "candidate_vmul_11"),
   ("vpow_2", "candidate_vpow_2"),
   ("vrsqrt_1", "candidate_vrsqrt_1"),
   ("vto_copy_21", "candidate_vto_copy_21"),
   ("vto_copy_22", "candidate_vto_copy_22"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["input0", "vadd_3", "vmean_1", "vmm_2", "vmul_10",
   "vmul_11", "vpow_2", "vrsqrt_1", "vto_copy_21", "vto_copy_22",
   "vto_copy_3", "vto_copy_4"]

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
    ProgramCorrespondence names (oldBlock 21 21) (newBlock 21 21) := by
  prove_register_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (oldBlock 21 21) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (oldBlock 42 7) (newBlock 42 7) := by
  prove_register_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (oldBlock 42 7) := by
  prove_bound_transfer capacity

private theorem old_layout : oldBlock 0 21 ++ (oldBlock 21 21 ++ (oldBlock 42 7)) = oldBlock 0 49 := rfl

private theorem new_layout : newBlock 0 21 ++ (newBlock 21 21 ++ (newBlock 42 7)) = newBlock 0 49 := rfl

private theorem binding : ProgramCorrespondence names (oldBlock 0 49) (newBlock 0 49) :=
  old_layout ▸ new_layout ▸ correspondence_append source0 (correspondence_append source1 (source2))

private theorem bounded (M : Algebra Word) : Transfers M limits (sourceBounds names limits) (oldBlock 0 49) :=
  old_layout ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds0 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds1 M) ((bounds2 M)))

attribute [local irreducible] relabel Kernels.candidate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : MemoryAs s "input0" 131072 (fun i => bf (tokens i))) (weights : MemoryAs s "candidate_vto_copy_3" 294912 (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0))))) (gain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    ∃ t, Trace (modelFor rest) limits (newBlock 0 49) s t ∧
      MemoryAs t "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))) ∧
      MemoryAs t "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent) := by
  let seed := relabel names.symm s
  have dataSource : MemoryAs seed "input0" 131072 (fun i => bf (tokens i)) :=
    source_memory (names := names) (source := "input0") (by decide +kernel) data
  have weightsSource : MemoryAs seed "vto_copy_3" 294912 (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) :=
    source_memory (names := names) (source := "vto_copy_3") (by decide +kernel) weights
  have gainSource : MemoryAs seed "vto_copy_4" 512 (fun _ => bf keyLatent) :=
    source_memory (names := names) (source := "vto_copy_4") (by decide +kernel) gain
  obtain ⟨t, ran, latent, word⟩ := ReferenceKey.execute rest seed dataSource weightsSource gainSource
  have safe := trace (modelFor rest) limits (sourceBounds names limits) _ (bounded _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (modelFor rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vmm_2") (by decide +kernel) latent,
    target_memory (names := names) (target := "candidate_vto_copy_22") (by decide +kernel) word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateKey
