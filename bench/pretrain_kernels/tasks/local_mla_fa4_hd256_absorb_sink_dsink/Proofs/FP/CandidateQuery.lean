import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateQuery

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
private abbrev oldBlock (start count : Nat) := (donor.drop (99 + start)).take count
private abbrev newBlock (start count : Nat) := (candidate.drop (90 + start)).take count

private def registerSwaps : List (RegName × RegName) :=
  [("r20_col", "r18_col"),
   ("r20_lane", "r18_lane"),
   ("r20_left", "r18_left"),
   ("r20_right", "r18_right"),
   ("r20_row", "r18_row"),
   ("r20_value", "r18_value"),
   ("r21_value", "r19_value"),
   ("r21_z", "r19_z"),
   ("r22_value", "r20_value"),
   ("r22_z", "r20_z"),
   ("r23_lane", "r21_lane"),
   ("r23_value", "r21_value"),
   ("r23_z", "r21_z"),
   ("r24_value", "r22_value"),
   ("r24_z", "r22_z"),
   ("r25_value", "r23_value"),
   ("r25_z", "r23_z"),
   ("r26_value", "r24_value"),
   ("r26_z", "r24_z"),
   ("r27_value", "r25_value"),
   ("r27_z", "r25_z"),
   ("r28_value", "r26_value"),
   ("r28_z", "r26_z"),
   ("r29_col", "r27_col"),
   ("r29_lane", "r27_lane"),
   ("r29_left", "r27_left"),
   ("r29_right", "r27_right"),
   ("r29_row", "r27_row"),
   ("r29_value", "r27_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vadd_2", "candidate_vadd_2"),
   ("vmean", "candidate_vmean"),
   ("vmm", "candidate_vmm"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmul_8", "candidate_vmul_8"),
   ("vmul_9", "candidate_vmul_9"),
   ("vpow_1", "candidate_vpow_1"),
   ("vrsqrt", "candidate_vrsqrt"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_19", "candidate_vto_copy_19"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_20", "candidate_vto_copy_20")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["input0", "vadd_2", "vmean", "vmm", "vmm_1",
   "vmul_8", "vmul_9", "vpow_1", "vrsqrt", "vto_copy",
   "vto_copy_1", "vto_copy_19", "vto_copy_2", "vto_copy_20"]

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
    ProgramCorrespondence names (oldBlock 42 15) (newBlock 42 15) := by
  prove_register_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (oldBlock 42 15) := by
  prove_bound_transfer capacity

private theorem old_layout : oldBlock 0 21 ++ (oldBlock 21 21 ++ (oldBlock 42 15)) = oldBlock 0 57 := rfl

private theorem new_layout : newBlock 0 21 ++ (newBlock 21 21 ++ (newBlock 42 15)) = newBlock 0 57 := rfl

private theorem binding : ProgramCorrespondence names (oldBlock 0 57) (newBlock 0 57) :=
  old_layout ▸ new_layout ▸ correspondence_append source0 (correspondence_append source1 (source2))

private theorem bounded (M : Algebra Word) : Transfers M limits (sourceBounds names limits) (oldBlock 0 57) :=
  old_layout ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds0 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds1 M) ((bounds2 M)))

attribute [local irreducible] relabel Kernels.candidate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : MemoryAs s "input0" 131072 (fun i => bf (tokens i))) (weights : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))) (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) (heads : MemoryAs s "candidate_vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))) :
    ∃ t, Trace (modelFor rest) limits (newBlock 0 57) s t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) := by
  let seed := relabel names.symm s
  have dataSource : MemoryAs seed "input0" 131072 (fun i => bf (tokens i)) :=
    source_memory (names := names) (source := "input0") (by decide +kernel) data
  have weightsSource : MemoryAs seed "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)) :=
    source_memory (names := names) (source := "vto_copy") (by decide +kernel) weights
  have gainSource : MemoryAs seed "vto_copy_1" 256 (fun _ => bf one16) :=
    source_memory (names := names) (source := "vto_copy_1") (by decide +kernel) gain
  have headsSource : MemoryAs seed "vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16)) :=
    source_memory (names := names) (source := "vto_copy_2") (by decide +kernel) heads
  obtain ⟨t, ran, query⟩ := ReferenceQuery.execute rest seed dataSource weightsSource gainSource headsSource
  have safe := trace (modelFor rest) limits (sourceBounds names limits) _ (bounded _) seed ran.safe
  exact ⟨relabel names t, binding.transfer_trace (modelFor rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vmm_1") (by decide +kernel) query⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateQuery
