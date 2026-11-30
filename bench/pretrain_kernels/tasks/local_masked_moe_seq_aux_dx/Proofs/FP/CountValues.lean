import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (perExpertCounts sequenceExpertCount last_sequence_counts)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def expertCount (lane : Nat) : Nat := perExpertCounts.getD lane 0

theorem expert_count (lane : Nat) (inside : lane < 16) :
    sequenceExpertCount 3 lane = expertCount lane := by
  have result := congrArg (fun a : List Nat => a.getD lane 0) last_sequence_counts
  simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, inside, expertCount] using result

theorem expert_count_small (lane : Nat) (inside : lane < 16) :
    expertCount lane ≤ 72 := by
  interval_cases lane <;> decide +kernel

theorem last_count_cells (s : State Word) (r : RegionName)
    (counts : ∀ i : Fin 64, s.mem r i.val = Cell.mk .int
      (Int.ofNat (sequenceExpertCount (i.val / 16) (i.val % 16)))) :
    ∀ lane < 16, s.mem r (48 + lane) = Cell.mk .int (Int.ofNat (expertCount lane)) := by
  intro lane inside
  have within : 48 + lane < 64 := by omega
  have row : (48 + lane) / 16 = 3 := by omega
  have index : (48 + lane) % 16 = lane := by omega
  simpa only [row, index, expert_count lane inside] using counts ⟨48 + lane, within⟩

private theorem lanes : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
  decide +kernel

theorem last_total (names : CountStage.Names) (s : State Word)
    (counts : ∀ lane < 16, s.mem names.source (48 + lane) =
      Cell.mk .int (Int.ofNat (expertCount lane))) :
    CountStage.total names s 3 16 = 12 := by
  simp (disch := decide) only [CountStage.total, lanes, List.foldl_cons, List.foldl_nil,
    show (3 : Nat) * 16 = 48 by decide, counts, Cell.read_same]
  decide +kernel

#axiomsClean expert_count
#axiomsClean expert_count_small
#axiomsClean last_count_cells
#axiomsClean last_total

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
