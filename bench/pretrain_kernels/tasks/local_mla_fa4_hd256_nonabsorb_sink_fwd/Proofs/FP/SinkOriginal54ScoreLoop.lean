import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal54DotScore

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

theorem frameOriginal54 {rows cols : Nat} (rest : Algebra Word) (n0 n1 n2 : Nat) (s : State Word)
    (g : Nat) (axes : AxesOriginal54 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm" ∨ ∀ i : TileIndex [rows,cols], off≠addressedOriginal54 n2 g i) :
    (workOriginal54 rest n0 n1 n2 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workOriginal54]
  exact State.scatter_frame "vbmm" (addressedOriginal54 n2 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure ScoreProgressOriginal54 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesOriginal54 128 128 a
  observed : MemoryAs a "vbmm" (g*16384) (fun _=>bf positiveInf16)
  frame : ∀ (r : RegionName) (off : Nat), r≠"vbmm" ∨ 262144≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareOriginal54 workOriginal54 in
theorem runScoreOriginal54At (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 n2 : Nat) (s : State Word)
    (left : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (leftFit : 524288≤b "vcat_2") (rightFit : 524288≤b "vcat_3") (outFit : 262144≤b "vbmm")
    (eq_n0 : n0=32768) (eq_n1 : n1=262144) (eq_n2 : n2=16384) :
    ∃ t, Trace (projectionModel rest) b (widthOriginal54 n0 n1 n2 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vbmm" 262144 (fun _=>bf positiveInf16) := by
  let a := prepareOriginal54 rest n0 n1 n2 128 128 s
  have first : Trace (projectionModel rest) b (startOriginal54 n0 n1 n2 128 128) s a.val :=
    ⟨a.property,safePrepareOriginal54 rest n0 n1 n2 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal54; rfl
  have start : ScoreProgressOriginal54 s 0 a.val :=
    ⟨preparedOriginal54 rest n0 n1 n2 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<16) (valid : ScoreProgressOriginal54 s g p) :
      ∃ t, Trace (projectionModel rest) b (bodyOriginal54 n0 n1 n2 128 128) (p.setReg "r56_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressOriginal54 s (g+1) t := by
    let t := workOriginal54 rest n0 n1 n2 128 128 p g valid.axes
    have step : Trace (projectionModel rest) b (bodyOriginal54 n0 n1 n2 128 128) (p.setReg "r56_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkOriginal54 rest n0 n1 n2 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1 eq_n2⟩
    have pLeft := memory_preserve valid.frame (by decide : ( "vcat_2" : RegionName) ≠ "vbmm") left
    have pRight := memory_preserve valid.frame (by decide : ( "vcat_3" : RegionName) ≠ "vbmm") right
    refine ⟨t.val,step,stableAxesOriginal54 rest n0 n1 n2 128 128 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off<g*16384
      · have away (i : TileIndex [128,128]) : off≠addressedOriginal54 n2 g i := by
          unfold addressedOriginal54
          rw [eq_n2]
          omega
        exact (frameOriginal54 rest n0 n1 n2 p g valid.axes "vbmm" off (Or.inr away)).trans (valid.observed off previous)
      · let offWithin := off-g*16384
        have within : offWithin<16384 := by unfold offWithin; omega
        let i := DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedOriginal54 n2 g i=off := by
          unfold addressedOriginal54
          rw [eq_n2]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact wordsOriginal54 rest n0 n1 n2 128 128 p g valid.axes (by decide) (by decide)
          pLeft pRight eq_n0 eq_n1 i
    · intro r off outside
      have away : r≠"vbmm" ∨ ∀ i : TileIndex [128,128], off≠addressedOriginal54 n2 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold addressedOriginal54
        rw [eq_n2]
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (frameOriginal54 rest n0 n1 n2 p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t,tail,finished⟩ := indexed_loop (projectionModel rest) b "r56_group" 16
    (bodyOriginal54 n0 n1 n2 128 128) (ScoreProgressOriginal54 s) a.val start advance
  rw [splitOriginal54]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem runScoreOriginal54 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (right : MemoryAs s "vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (leftFit : 524288≤b "vcat_2") (rightFit : 524288≤b "vcat_3") (outFit : 262144≤b "vbmm") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 293).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vbmm" 262144 (fun _=>bf positiveInf16) := by
  rw [←widthOriginal54_exact]
  exact runScoreOriginal54At rest b 32768 262144 16384 s left right leftFit rightFit outFit rfl rfl rfl

#axiomsClean runScoreOriginal54
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
