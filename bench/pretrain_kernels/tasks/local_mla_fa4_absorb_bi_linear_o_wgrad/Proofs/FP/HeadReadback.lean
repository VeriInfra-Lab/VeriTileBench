import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutputCode
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.HeadReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open HeadOutput (Axes work prepare start prepared safePrepare body safeWork stableAxes code_exact split)
open ValueReadback (ZeroProduct ZeroProducts mul_read_zero)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 23000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private def address {m n : Nat} (g : Nat) (i : TileIndex [m,n]) :=
  g * 32768 + i.1.val * 128 + i.2.1.val

private theorem injective_address (m n g : Nat) (columns : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem words (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (colsFit : n ≤ 128)
    (left : ZeroProducts s "candidate_vcat_2" 1048576)
    (right : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun j => bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [m,n]) (rowsFit : m ≤ 256) :
    (work rest m n s g.val axes).val.mem "candidate_vbmm_3" (address g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_3" (address g.val) _ _ i (injective_address m n g.val colsFit)]
  try dsimp only
  have gh := g.isLt
  have ch : i.2.1.val < 128 := i.2.1.isLt.trans_le colsFit
  have rowFit := i.1.isLt.trans_le rowsFit
  have lhs (l : Fin 512) :
      let x := g.val%8*131072+i.1.val*512+l.val
      ZeroProduct (s.mem "candidate_vcat_2" (x/512%256*4096+x/131072%8*512+x%512)) := by
    dsimp only
    have lh := l.isLt
    apply left
    omega
  have rhs (l : Fin 512) :
      (let x := g.val%8*65536+l.val*128+i.2.1.val
       (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16) =
        store16 plus16 := by
    let x := g.val%8*65536+l.val*128+i.2.1.val
    have lh := l.isLt
    change (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16 = _
    have same : x/65536%8*131072+x%128*512+x/128%512+65536 =
        g.val * 131072 + i.2.1.val * 512 + l.val + 65536 := by dsimp only [x]; omega
    rw [same,right _ (by omega),read_bf]
    have off := HeadOutput.value_head_off_first_lane g.val i.2.1.val l.val ch lh
    simp [off]
  apply zero_result rest
  intro l
  rw [rhs l]
  exact mul_read_zero (lhs l)

private theorem frame (rest : Algebra Word) (s : State Word)
    (g : Nat) (axes : Axes 256 128 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ address g i) :
    (work rest 256 128 s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_3" (address g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def OutputRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (row : Fin 256) (lane : Fin 128),
    s.mem "candidate_vbmm_3" (g.val * 32768 + row.val * 128 + lane.val) = bf plus16

private structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : Axes 256 128 a
  data : ∀ (head : Fin 8) (row : Fin 256) (lane : Fin 128), head.val < g →
    a.mem "candidate_vbmm_3" (head.val * 32768 + row.val * 128 + lane.val) = bf plus16
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_3" ∨ 262144 ≤ off → a.mem r off = s.mem r off

attribute [local irreducible] prepare work in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (value : ZeroProducts s "candidate_vcat_2" 1048576)
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576 (fun j =>
      bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (valueFit : 1048576 ≤ b "candidate_vcat_2") (weightFit : 1048576 ≤ b "candidate_vto_copy_5")
    (outFit : 262144 ≤ b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 431).take 4) s t ∧ OutputRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_3" ∨ 262144 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 256 128 s
  have first : Trace (model rest) b (start 256 128) s a.val :=
    ⟨a.property,safePrepare rest 256 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have init : Progress s 0 a.val :=
    ⟨prepared rest 256 128 s,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (z : State Word) (live : g < 8) (valid : Progress s g z) :
      ∃ t, Trace (model rest) b (body 256 128) (z.setReg "r81_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := work rest 256 128 z g valid.axes
    have traced : Trace (model rest) b (body 256 128) (z.setReg "r81_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property,safeWork rest 256 128 z g valid.axes b (Nat.le_refl _) (Nat.le_refl _) live valueFit weightFit outFit⟩
    have v : ZeroProducts z "candidate_vcat_2" 1048576 := by
      intro off inside
      rw [valid.frame "candidate_vcat_2" off (Or.inl (by decide))]
      exact value off inside
    have w := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_3") weights
    refine ⟨t.val,traced,stableAxes rest 256 128 z g valid.axes,?_,?_⟩
    · intro head row lane done
      by_cases before : head.val < g
      · have lh := lane.isLt
        have rh := row.isLt
        have outside (i : TileIndex [256,128]) : head.val * 32768 + row.val * 128 + lane.val ≠ address g i := by
          unfold address
          omega
        exact (frame rest z g valid.axes "candidate_vbmm_3" _ (Or.inr outside)).trans (valid.data head row lane before)
      · have current : head.val = g := by omega
        let i : TileIndex [256,128] := (row,lane,PUnit.unit)
        have matched : address g i = head.val * 32768 + row.val * 128 + lane.val := by simp [address,i,current]
        rw [← matched]
        exact words rest 256 128 z ⟨g,live⟩ valid.axes (Nat.le_refl _) v w i (Nat.le_refl _)
    · intro r off safe
      have away : r ≠ "candidate_vbmm_3" ∨ ∀ i : TileIndex [256,128], off ≠ address g i := by
        refine safe.imp_right (fun far i => ?_)
        have hr := i.1.isLt
        have hc := i.2.1.isLt
        unfold address
        omega
      exact (frame rest z g valid.axes r off away).trans (valid.frame r off safe)
  obtain ⟨t,tail,done⟩ := indexed_loop (model rest) b "r81_group" 8 (body 256 128)
    (Progress s) a.val init advance
  rw [← code_exact, split]
  exact ⟨t,first.concat tail,fun g r l => done.data g r l g.isLt,done.frame⟩

theorem flat_words {s : State Word} (observed : OutputRows s) :
    MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  intro offset inside
  let g : Fin 8 := ⟨offset / 32768,by omega⟩
  let row : Fin 256 := ⟨offset / 128 % 256,by omega⟩
  let lane : Fin 128 := ⟨offset % 128,by omega⟩
  have address : g.val * 32768 + row.val * 128 + lane.val = offset := by
    dsimp only [g,row,lane]
    omega
  simpa only [address] using observed g row lane

#axiomsClean flat_words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.HeadReadback
