import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAbsorbedQueryWords
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private def writeAddress (group : Nat) (i : TileIndex [128,512]) :=
  group * 65536 + i.1.val * 512 + i.2.1.val

private theorem frame (rest : Algebra Word) (s : State Word)
    (group : Nat) (axes : Axes 128 512 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_2" ∨ ∀ i : TileIndex [128,512], off ≠ writeAddress group i) :
    (group_run rest 128 512 s group axes).val.mem r off = s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_2" (writeAddress group) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def outputWord (off : Nat) : Cell Word := bf (DotWords.absorbed (decide (off % 512 = 0)))

private structure Progress (s : State Word) (group : Nat) (a : State Word) : Prop where
  axes : Axes 128 512 a
  data : MemoryAs a "candidate_vbmm_2" (group * 65536) outputWord
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_2" ∨ 524288 ≤ off → a.mem r off = s.mem r off

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

attribute [local irreducible] prepare group_run in
theorem execute (rest : Algebra Word) (shifted : Bool) (b : RegionName → Nat) (s : State Word)
    (queries : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (queryFit : 196608 ≤ b "candidate_vmm_1") (weightFit : 1048576 ≤ b "candidate_vto_copy_5")
    (outFit : 524288 ≤ b "candidate_vbmm_2") :
    ∃ t, Trace (model rest) b ((SourceLayout.candidateBody shifted).drop 311 |>.take 4) s t ∧
      MemoryAs t "candidate_vbmm_2" 524288 outputWord ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_2" ∨ 524288 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 128 512 s
  have first : Trace (model rest) b (axesCode 128 512) s a.val :=
    ⟨a.property, prepare_safe rest 128 512 s b⟩
  have same : a.val.mem = s.mem := prepare_memory rest 128 512 s
  have start : Progress s 0 a.val :=
    ⟨axes_ready rest 128 512 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (valid : Progress s g p) :
      ∃ t, Trace (model rest) b (groupCode 128 512)
        (p.setReg "r60_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := group_run rest 128 512 p g valid.axes
    have step : Trace (model rest) b (groupCode 128 512)
        (p.setReg "r60_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, group_safe rest 128 512 p g valid.axes b
        (Nat.le_refl _) (Nat.le_refl _) live queryFit weightFit outFit⟩
    have left := memory_preserve valid.frame (by decide : ("candidate_vmm_1" : RegionName) ≠ "candidate_vbmm_2") queries
    have right := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_2") weights
    refine ⟨t.val,step,keep_axes rest 128 512 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off < g * 65536
      · have away (i : TileIndex [128,512]) : off ≠ writeAddress g i := by
          unfold writeAddress
          omega
        exact (frame rest p g valid.axes "candidate_vbmm_2" off (Or.inr away)).trans
          (valid.data off previous)
      · let localOffset := off - g * 65536
        have fits : localOffset < 65536 := by unfold localOffset; omega
        let i := FP.DenseTile.matrixIndex 128 512 localOffset fits
        have rowColumn : i.1.val * 512 + i.2.1.val = localOffset := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using FP.DenseTile.matrixIndex_offset 128 512 localOffset fits
        have offset : writeAddress g i = off := by unfold writeAddress; unfold localOffset at rowColumn; omega
        have lane : off % 512 = i.2.1.val := by
          have hc := i.2.1.isLt
          unfold writeAddress at offset
          omega
        rw [outputWord, lane, ← offset]
        exact word_at rest 128 512 p g valid.axes (Nat.le_refl _) (Nat.le_refl _) live left right i
    · intro r off outside
      have away : r ≠ "candidate_vbmm_2" ∨ ∀ i : TileIndex [128,512], off ≠ writeAddress g i := by
        refine outside.imp_right (fun far i => ?_)
        have row := i.1.isLt
        have col := i.2.1.isLt
        unfold writeAddress
        omega
      exact (frame rest p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t, tail, finished⟩ := indexed_loop (model rest) b "r60_group" 8
    (groupCode 128 512) (Progress s) a.val start advance
  rw [← source shifted, partition]
  exact ⟨t, first.concat tail, finished.data, finished.frame⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery
