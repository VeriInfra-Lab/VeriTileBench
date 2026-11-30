import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MatrixCandidate55
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MatrixCandidate66

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def addressedCandidate55 {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem injCandidate55 (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@addressedCandidate55 rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold addressedCandidate55 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem planeModuloCandidate55 (b c : Nat) (l : Nat) (fit : l<192) :
    (b*24576+c*192 + l)%192=l := by omega

theorem wordsCandidate55 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate55 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : MemoryAs s "candidate_vto_copy_20" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_21" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (fixed_n0 : n0=24576) (i : TileIndex [rows,cols]) :
    (workCandidate55 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_2" (addressedCandidate55 n1 group i)=fp positiveInfinity := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_2" (addressedCandidate55 n1 group) _ _ i (injCandidate55 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 192) :
      (s.mem "candidate_vto_copy_20" ((group%8*24576+i.1.val*192+l.val)/24576%8*24576+(group%8*24576+i.1.val*192+l.val)/192%128*192+(group%8*24576+i.1.val*192+l.val)%192)).read .real = store32 (witnessHead32 Bool.true (decide (l.val=0))) := by
    let p := group%8*24576+i.1.val*192+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p/192%128*192+p%192<196608 := by omega
    change (s.mem "candidate_vto_copy_20" (p/24576%8*24576+p/192%128*192+p%192)).read .real=_
    rw [left _ address,read_fp]
    have atLane : (p/24576%8*24576+p/192%128*192+p%192)%192=l.val := by
      have same : p%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate55 _ _ l.val lane
    rw [atLane]
  have rhs (l : Fin 192) :
      (s.mem "candidate_vto_copy_21" ((group%8*24576+l.val*128+i.2.1.val)/24576%8*24576+(group%8*24576+l.val*128+i.2.1.val)%128*192+(group%8*24576+l.val*128+i.2.1.val)/128%192)).read .real = store32 (witnessHead32 Bool.false (decide (l.val=0))) := by
    let p := group%8*24576+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p%128*192+p/128%192<196608 := by omega
    change (s.mem "candidate_vto_copy_21" (p/24576%8*24576+p%128*192+p/128%192)).read .real=_
    rw [right _ address,read_fp]
    have atLane : (p/24576%8*24576+p%128*192+p/128%192)%192=l.val := by
      have same : p/128%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate55 _ _ l.val lane
    rw [atLane]
  apply overflow_score rest (show 0 < 192 by decide)
  · intro l
    exact lhs l
  · intro l
    exact rhs l

#axiomsClean wordsCandidate55
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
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
  observed : MemoryAs a "candidate_vbmm_2" (g*16384) (fun _=>fp positiveInfinity)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate55 workCandidate55 in
theorem runScoreCandidate55At (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_20" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_21" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (leftFit : 196608≤b "candidate_vto_copy_20") (rightFit : 196608≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_2")
    (eq_n0 : n0=24576) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp positiveInfinity) := by
  let a := prepareCandidate55 rest n0 n1 128 128 s
  have first : Trace (model rest) b (startCandidate55 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate55 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate55; rfl
  have start : ScoreProgressCandidate55 s 0 a.val :=
    ⟨preparedCandidate55 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : ScoreProgressCandidate55 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r55_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressCandidate55 s (g+1) t := by
    let t := workCandidate55 rest n0 n1 128 128 p g valid.axes
    have step : Trace (model rest) b (bodyCandidate55 n0 n1 128 128) (p.setReg "r55_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate55 rest n0 n1 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1⟩
    have pLeft := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_20" : RegionName) ≠ "candidate_vbmm_2") left
    have pRight := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_21" : RegionName) ≠ "candidate_vbmm_2") right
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
        let i := VeriTile.Triton.FP.DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using VeriTile.Triton.FP.DenseTile.matrixIndex_offset 128 128 offWithin within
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
  obtain ⟨t,tail,finished⟩ := indexed_loop (model rest) b "r55_group" 8
    (bodyCandidate55 n0 n1 128 128) (ScoreProgressCandidate55 s) a.val start advance
  rw [splitCandidate55]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem runScoreCandidate55 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_20" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_21" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (leftFit : 196608≤b "candidate_vto_copy_20") (rightFit : 196608≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_2") :
    ∃ t, Trace (model rest) b candidate55.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp positiveInfinity) := by
  rw [←widthCandidate55_exact]
  exact runScoreCandidate55At rest b 24576 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean runScoreCandidate55
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def addressedCandidate66 {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem injCandidate66 (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@addressedCandidate66 rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold addressedCandidate66 at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem planeModuloCandidate66 (b c : Nat) (l : Nat) (fit : l<192) :
    (b*24576+c*192 + l)%192=l := by omega

theorem wordsCandidate66 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate66 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : MemoryAs s "candidate_vto_copy_23" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_24" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (fixed_n0 : n0=24576) (i : TileIndex [rows,cols]) :
    (workCandidate66 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_4" (addressedCandidate66 n1 group i)=fp positiveInfinity := by
  simp only [workCandidate66]
  erw [State.scatter_readback "candidate_vbmm_4" (addressedCandidate66 n1 group) _ _ i (injCandidate66 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 192) :
      (s.mem "candidate_vto_copy_23" ((group%8*24576+i.1.val*192+l.val)/24576%8*24576+(group%8*24576+i.1.val*192+l.val)/192%128*192+(group%8*24576+i.1.val*192+l.val)%192)).read .real = store32 (witnessHead32 Bool.true (decide (l.val=0))) := by
    let p := group%8*24576+i.1.val*192+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p/192%128*192+p%192<196608 := by omega
    change (s.mem "candidate_vto_copy_23" (p/24576%8*24576+p/192%128*192+p%192)).read .real=_
    rw [left _ address,read_fp]
    have atLane : (p/24576%8*24576+p/192%128*192+p%192)%192=l.val := by
      have same : p%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    rw [atLane]
  have rhs (l : Fin 192) :
      (s.mem "candidate_vto_copy_24" ((group%8*24576+l.val*128+i.2.1.val)/24576%8*24576+(group%8*24576+l.val*128+i.2.1.val)%128*192+(group%8*24576+l.val*128+i.2.1.val)/128%192)).read .real = store32 (witnessHead32 Bool.false (decide (l.val=0))) := by
    let p := group%8*24576+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p%128*192+p/128%192<196608 := by omega
    change (s.mem "candidate_vto_copy_24" (p/24576%8*24576+p%128*192+p/128%192)).read .real=_
    rw [right _ address,read_fp]
    have atLane : (p/24576%8*24576+p%128*192+p/128%192)%192=l.val := by
      have same : p/128%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    rw [atLane]
  apply overflow_score rest (show 0 < 192 by decide)
  · intro l
    exact lhs l
  · intro l
    exact rhs l

#axiomsClean wordsCandidate66
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem frameCandidate66 {rows cols : Nat} (rest : Algebra Word) (n0 n1 : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate66 rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [rows,cols], off≠addressedCandidate66 n1 g i) :
    (workCandidate66 rest n0 n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [workCandidate66]
  exact State.scatter_frame "candidate_vbmm_4" (addressedCandidate66 n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

structure ScoreProgressCandidate66 (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : AxesCandidate66 128 128 a
  observed : MemoryAs a "candidate_vbmm_4" (g*16384) (fun _=>fp positiveInfinity)
  frame : ∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_4" ∨ 131072≤off → a.mem r off=s.mem r off

attribute [local irreducible] prepareCandidate66 workCandidate66 in
theorem runScoreCandidate66At (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_23" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_24" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (leftFit : 196608≤b "candidate_vto_copy_23") (rightFit : 196608≤b "candidate_vto_copy_24") (outFit : 131072≤b "candidate_vbmm_4")
    (eq_n0 : n0=24576) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate66 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_4" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp positiveInfinity) := by
  let a := prepareCandidate66 rest n0 n1 128 128 s
  have first : Trace (model rest) b (startCandidate66 n0 n1 128 128) s a.val :=
    ⟨a.property,safePrepareCandidate66 rest n0 n1 128 128 s b⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate66; rfl
  have start : ScoreProgressCandidate66 s 0 a.val :=
    ⟨preparedCandidate66 rest n0 n1 128 128 s,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _=>congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g<8) (valid : ScoreProgressCandidate66 s g p) :
      ∃ t, Trace (model rest) b (bodyCandidate66 n0 n1 128 128) (p.setReg "r66_group" .nat [] (fun _=>g)) t ∧
        ScoreProgressCandidate66 s (g+1) t := by
    let t := workCandidate66 rest n0 n1 128 128 p g valid.axes
    have step : Trace (model rest) b (bodyCandidate66 n0 n1 128 128) (p.setReg "r66_group" .nat [] (fun _=>g)) t.val :=
      ⟨t.property,safeWorkCandidate66 rest n0 n1 128 128 p g valid.axes b
        (by decide) (by decide) live leftFit rightFit outFit eq_n0 eq_n1⟩
    have pLeft := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_23" : RegionName) ≠ "candidate_vbmm_4") left
    have pRight := memory_preserve valid.frame (by decide : ( "candidate_vto_copy_24" : RegionName) ≠ "candidate_vbmm_4") right
    refine ⟨t.val,step,stableAxesCandidate66 rest n0 n1 128 128 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off<g*16384
      · have away (i : TileIndex [128,128]) : off≠addressedCandidate66 n1 g i := by
          unfold addressedCandidate66
          rw [eq_n1]
          omega
        exact (frameCandidate66 rest n0 n1 p g valid.axes "candidate_vbmm_4" off (Or.inr away)).trans (valid.observed off previous)
      · let offWithin := off-g*16384
        have within : offWithin<16384 := by unfold offWithin; omega
        let i := VeriTile.Triton.FP.DenseTile.matrixIndex 128 128 offWithin within
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using VeriTile.Triton.FP.DenseTile.matrixIndex_offset 128 128 offWithin within
        have loc : addressedCandidate66 n1 g i=off := by
          unfold addressedCandidate66
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact wordsCandidate66 rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
          pLeft pRight eq_n0 i
    · intro r off outside
      have away : r≠"candidate_vbmm_4" ∨ ∀ i : TileIndex [128,128], off≠addressedCandidate66 n1 g i := by
        refine outside.imp_right (fun far i => ?_)
        unfold addressedCandidate66
        rw [eq_n1]
        have h1 := i.1.isLt
        have h2 := i.2.1.isLt
        omega
      exact (frameCandidate66 rest n0 n1 p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t,tail,finished⟩ := indexed_loop (model rest) b "r66_group" 8
    (bodyCandidate66 n0 n1 128 128) (ScoreProgressCandidate66 s) a.val start advance
  rw [splitCandidate66]
  exact ⟨t,first.concat tail,finished.frame,finished.observed⟩

theorem runScoreCandidate66 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_23" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (right : MemoryAs s "candidate_vto_copy_24" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (leftFit : 196608≤b "candidate_vto_copy_23") (rightFit : 196608≤b "candidate_vto_copy_24") (outFit : 131072≤b "candidate_vbmm_4") :
    ∃ t, Trace (model rest) b candidate66.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_4" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp positiveInfinity) := by
  rw [←widthCandidate66_exact]
  exact runScoreCandidate66At rest b 24576 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean runScoreCandidate66
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
