import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateZeroPlaneDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private theorem read_zero (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate55 rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (left : MemoryAs s "candidate_vto_copy_22" 262144 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_23" 262144 (fun _ => fp zero32))
    (fixed_n0 : n0 = 32768) (i : TileIndex [rows, cols]) :
    (workCandidate55 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_2"
      (addressedCandidate55 n1 group i) = fp zero32 := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_2" (addressedCandidate55 n1 group) _ _ i
    (injCandidate55 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0, canonical_fp32_load]
  apply congrArg (Cell.mk .real)
  apply ZeroDot.fp32 (projectionRest rest) (show 0 < 256 by decide)
  intro lane
  have fit (a b c : Nat) : a % 8 * 32768 + b % 128 * 256 + c % 256 < 262144 := by omega
  rw [left _ (fit _ _ _), right _ (fit _ _ _), read_fp]
  decide +kernel

structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate55 128 128 a
  observed : MemoryAs a "candidate_vbmm_2" (g*16384) (fun _ => fp zero32)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate55 workCandidate55 in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_22" 262144 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_23" 262144 (fun _ => fp zero32))
    (leftFit : 262144≤b "candidate_vto_copy_22") (rightFit : 262144≤b "candidate_vto_copy_23") (outFit : 131072≤b "candidate_vbmm_2")
    (eq_n0 : n0=32768) (eq_n1 : n1=16384) :
    ∃ t, Trace (projectionModel rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _ => fp zero32) := by
  let a := prepareCandidate55 rest n0 n1 128 128 s
  have first : Trace (projectionModel rest) b (startCandidate55 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate55 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate55; rfl
  have start : Progress s 0 a.val :=
    ⟨preparedCandidate55 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : Progress s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r57_group" .nat [] (fun _=>g)) t ∧
        Progress s (g+1) t := by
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
        let i := FP.DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using FP.DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedCandidate55 n1 g i=off := by
          unfold addressedCandidate55
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact read_zero rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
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
    (bodyCandidate55 n0 n1 128 128) (Progress s) a.val start advance
  rw [splitCandidate55]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateZeroPlaneDot
