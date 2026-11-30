import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate55DotScore

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem frameCandidate55 {rows cols : Nat} (rest : Algebra Word) (n0 n1 : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate55 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠addressedCandidate55 n1 g i) :
    (workCandidate55 rest n0 n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate55]
  exact State.scatter_frame "candidate_vbmm_2" (addressedCandidate55 n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure ScoreProgressCandidate55 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate55 128 128 a
  observed : MemoryAs a "candidate_vbmm_2" (g*16384) (fun _=>fp scoreWord)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate55 workCandidate55 in
theorem runScoreCandidate55At (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_22" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "candidate_vto_copy_23" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (leftFit : 262144≤b "candidate_vto_copy_22") (rightFit : 262144≤b "candidate_vto_copy_23") (outFit : 131072≤b "candidate_vbmm_2")
    (eq_n0 : n0=32768) (eq_n1 : n1=16384) :
    ∃ t, Trace (projectionModel rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp scoreWord) := by
  let a := prepareCandidate55 rest n0 n1 128 128 s
  have first : Trace (projectionModel rest) b (startCandidate55 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate55 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate55; rfl
  have start : ScoreProgressCandidate55 s 0 a.val :=
    ⟨preparedCandidate55 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : ScoreProgressCandidate55 s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r57_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressCandidate55 s (g+1) t := by
    let t := workCandidate55 rest n0 n1 128 128 p g valid.axes
    have step : Trace (projectionModel rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r57_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate55 rest n0 n1 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1⟩
    have pLeft := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_22" : RegionName) ≠ "candidate_vbmm_2") left
    have pRight := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_23" : RegionName) ≠ "candidate_vbmm_2") right
    refine ⟨t.val,step,stableAxesCandidate55 rest n0 n1 128 128 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off<g*16384
      · have away (i : TileIndex [128,128]) : off≠addressedCandidate55 n1 g i := by
          unfold addressedCandidate55
          rw [eq_n1]
          omega
        exact (frameCandidate55 rest n0 n1 p g valid.axes "candidate_vbmm_2" off (Or.inr away)).trans (valid.observed off previous)
      · let offWithin := off-g*16384
        have within : offWithin<16384 := by unfold offWithin; omega
        let i := DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedCandidate55 n1 g i=off := by
          unfold addressedCandidate55
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact wordsCandidate55 rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
          pLeft pRight eq_n0 i
    · intro r off outside
      have away : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [128,128], off≠addressedCandidate55 n1 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold addressedCandidate55
        rw [eq_n1]
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (frameCandidate55 rest n0 n1 p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t,tail,finished⟩ := indexed_loop (projectionModel rest) b "r57_group" 8
    (bodyCandidate55 n0 n1 128 128) (ScoreProgressCandidate55 s) a.val start advance
  rw [splitCandidate55]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem runScoreCandidate55 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_22" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "candidate_vto_copy_23" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (leftFit : 262144≤b "candidate_vto_copy_22") (rightFit : 262144≤b "candidate_vto_copy_23") (outFit : 131072≤b "candidate_vbmm_2") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 294).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp scoreWord) := by
  rw [←widthCandidate55_exact]
  exact runScoreCandidate55At rest b 32768 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean runScoreCandidate55
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
