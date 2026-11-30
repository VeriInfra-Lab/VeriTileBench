import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate66ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardPack

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardScoreDot
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore
open StandardPack (Head32 read32)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)
open VeriTile.Triton.FP.PermutePair (store32)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

set_option linter.unusedSimpArgs false

private theorem cell55 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate55 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : Head32 s "candidate_vto_copy_20" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_21" 196608 Bool.false)
    (fixed_n0 : n0=24576) (i : TileIndex [rows,cols]) :
    (workCandidate55 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_2" (addressedCandidate55 n1 group i)=fp scoreWord := by
  simp only [workCandidate55]
  erw [State.scatter_readback "candidate_vbmm_2" (addressedCandidate55 n1 group) _ _ i (injCandidate55 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 192) :
      let w := (s.mem "candidate_vto_copy_20" ((group%8*24576+i.1.val*192+l.val)/24576%8*24576+(group%8*24576+i.1.val*192+l.val)/192%128*192+(group%8*24576+i.1.val*192+l.val)%192)).read .real
      if l.val = 0 then w.f32 = headWord Bool.true else IsZero w.f32 := by
    let p := group%8*24576+i.1.val*192+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p/192%128*192+p%192<196608 := by omega
    have atLane : (p/24576%8*24576+p/192%128*192+p%192)%192=l.val := by
      have same : p%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate55 _ _ l.val lane
    exact read32 left address atLane
  have rhs (l : Fin 192) :
      let w := (s.mem "candidate_vto_copy_21" ((group%8*24576+l.val*128+i.2.1.val)/24576%8*24576+(group%8*24576+l.val*128+i.2.1.val)%128*192+(group%8*24576+l.val*128+i.2.1.val)/128%192)).read .real
      if l.val = 0 then w.f32 = headWord Bool.false else IsZero w.f32 := by
    let p := group%8*24576+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p%128*192+p/128%192<196608 := by omega
    have atLane : (p/24576%8*24576+p%128*192+p/128%192)%192=l.val := by
      have same : p/128%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate55 _ _ l.val lane
    exact read32 right address atLane
  exact congrArg (Cell.mk .real)
    (local_mla_fa4_absorb_varlen_dx.WideScoreWords.score rest (by decide : 0 < 192) _ _ i
      (lhs 0) (rhs 0)
      (fun j other => by simpa only [if_neg other] using lhs j)
      (fun j other => by simpa only [if_neg other] using rhs j))

private theorem loop55 (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : Head32 s "candidate_vto_copy_20" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_21" 196608 Bool.false)
    (leftFit : 196608≤b "candidate_vto_copy_20") (rightFit : 196608≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_2")
    (eq_n0 : n0=24576) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate55 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp scoreWord) := by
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
    have pLeft : Head32 p "candidate_vto_copy_20" 196608 Bool.true := by
      intro i hi
      rw [valid.frame "candidate_vto_copy_20" i (Or.inl (by decide))]
      exact left i hi
    have pRight : Head32 p "candidate_vto_copy_21" 196608 Bool.false := by
      intro i hi
      rw [valid.frame "candidate_vto_copy_21" i (Or.inl (by decide))]
      exact right i hi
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
        let i : TileIndex [128,128] :=
          (⟨offWithin / 128, by omega⟩, ⟨offWithin % 128, by omega⟩, PUnit.unit)
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          dsimp only [i]
          omega
        have loc : addressedCandidate55 n1 g i=off := by
          unfold addressedCandidate55
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact cell55 rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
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

theorem run55 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : Head32 s "candidate_vto_copy_20" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_21" 196608 Bool.false)
    (leftFit : 196608≤b "candidate_vto_copy_20") (rightFit : 196608≤b "candidate_vto_copy_21") (outFit : 131072≤b "candidate_vbmm_2") :
    ∃ t, Trace (model rest) b candidate55.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_2" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _=>fp scoreWord) := by
  rw [←widthCandidate55_exact]
  exact loop55 rest b 24576 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean run55

private theorem cell66 (rest : Algebra Word) (n0 n1 : Nat) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : AxesCandidate66 rows cols s) (rowsFit : rows≤128) (colsFit : cols≤128)
    (left : Head32 s "candidate_vto_copy_23" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_24" 196608 Bool.false)
    (fixed_n0 : n0=24576) (i : TileIndex [rows,cols]) :
    (workCandidate66 rest n0 n1 rows cols s group axes).val.mem "candidate_vbmm_4" (addressedCandidate66 n1 group i)=fp scoreWord := by
  simp only [workCandidate66]
  erw [State.scatter_readback "candidate_vbmm_4" (addressedCandidate66 n1 group) _ _ i (injCandidate66 rows cols n1 group colsFit)]
  try dsimp only
  simp only [fixed_n0,canonical_fp32_load]
  have lhs (l : Fin 192) :
      let w := (s.mem "candidate_vto_copy_23" ((group%8*24576+i.1.val*192+l.val)/24576%8*24576+(group%8*24576+i.1.val*192+l.val)/192%128*192+(group%8*24576+i.1.val*192+l.val)%192)).read .real
      if l.val = 0 then w.f32 = headWord Bool.true else IsZero w.f32 := by
    let p := group%8*24576+i.1.val*192+l.val
    have r := i.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p/192%128*192+p%192<196608 := by omega
    have atLane : (p/24576%8*24576+p/192%128*192+p%192)%192=l.val := by
      have same : p%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    exact read32 left address atLane
  have rhs (l : Fin 192) :
      let w := (s.mem "candidate_vto_copy_24" ((group%8*24576+l.val*128+i.2.1.val)/24576%8*24576+(group%8*24576+l.val*128+i.2.1.val)%128*192+(group%8*24576+l.val*128+i.2.1.val)/128%192)).read .real
      if l.val = 0 then w.f32 = headWord Bool.false else IsZero w.f32 := by
    let p := group%8*24576+l.val*128+i.2.1.val
    have c := i.2.1.isLt
    have lane := l.isLt
    have address : p/24576%8*24576+p%128*192+p/128%192<196608 := by omega
    have atLane : (p/24576%8*24576+p%128*192+p/128%192)%192=l.val := by
      have same : p/128%192=l.val := by dsimp [p]; omega
      rw [same]
      exact planeModuloCandidate66 _ _ l.val lane
    exact read32 right address atLane
  exact congrArg (Cell.mk .real)
    (local_mla_fa4_absorb_varlen_dx.WideScoreWords.score rest (by decide : 0 < 192) _ _ i
      (lhs 0) (rhs 0)
      (fun j other => by simpa only [if_neg other] using lhs j)
      (fun j other => by simpa only [if_neg other] using rhs j))

private theorem loop66 (rest : Algebra Word) (b : RegionName→Nat) (n0 n1 : Nat) (s : State Word)
    (left : Head32 s "candidate_vto_copy_23" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_24" 196608 Bool.false)
    (leftFit : 196608≤b "candidate_vto_copy_23") (rightFit : 196608≤b "candidate_vto_copy_24") (outFit : 131072≤b "candidate_vbmm_4")
    (eq_n0 : n0=24576) (eq_n1 : n1=16384) :
    ∃ t, Trace (model rest) b (widthCandidate66 n0 n1 128 128).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_4" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp scoreWord) := by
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
    have pLeft : Head32 p "candidate_vto_copy_23" 196608 Bool.true := by
      intro i hi
      rw [valid.frame "candidate_vto_copy_23" i (Or.inl (by decide))]
      exact left i hi
    have pRight : Head32 p "candidate_vto_copy_24" 196608 Bool.false := by
      intro i hi
      rw [valid.frame "candidate_vto_copy_24" i (Or.inl (by decide))]
      exact right i hi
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
        let i : TileIndex [128,128] :=
          (⟨offWithin / 128, by omega⟩, ⟨offWithin % 128, by omega⟩, PUnit.unit)
        have linear : i.1.val*128+i.2.1.val=offWithin := by
          dsimp only [i]
          omega
        have loc : addressedCandidate66 n1 g i=off := by
          unfold addressedCandidate66
          rw [eq_n1]
          unfold offWithin at linear
          omega
        rw [←loc]
        exact cell66 rest n0 n1 128 128 p g valid.axes (by decide) (by decide)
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

theorem run66 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (left : Head32 s "candidate_vto_copy_23" 196608 Bool.true)
    (right : Head32 s "candidate_vto_copy_24" 196608 Bool.false)
    (leftFit : 196608≤b "candidate_vto_copy_23") (rightFit : 196608≤b "candidate_vto_copy_24") (outFit : 131072≤b "candidate_vbmm_4") :
    ∃ t, Trace (model rest) b candidate66.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_4" ∨ 131072≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp scoreWord) := by
  rw [←widthCandidate66_exact]
  exact loop66 rest b 24576 16384 s left right leftFit rightFit outFit rfl rfl

#axiomsClean run66

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardScoreDot
