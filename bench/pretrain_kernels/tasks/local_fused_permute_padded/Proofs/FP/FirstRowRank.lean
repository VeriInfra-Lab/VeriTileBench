import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.RankIndex
namespace VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FusedPermutePair
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev cell (j : Fin 128) : TileIndex [256,128] := (0,j,PUnit.unit)

def Scores (s : State Word) : Prop :=
  ∀ j : Fin 128, (s.mem "parameter0" j.val).read .real = store32 zero32

def Ranking (cursor : Nat) (s : State Word) : Prop :=
  Scores s ∧ ∃ values rank, Rank1Ready s values rank ∧
    (∀ j : Fin 128, values (cell j) = store32 zero32) ∧
    (∀ j : Fin 128, rank (cell j) = Int.ofNat (min cursor j.val))

theorem begin_rank (rest : Algebra Word) (s : State Word) (scores : Scores s) :
    Ranking 0 (rank1Start rest s).val := by
  obtain ⟨values,rank,h⟩ := rank1StartReady rest s
  refine ⟨scores,values,rank,h,?_,?_⟩
  · intro j
    have hv := h.values
    simp [rank1Start,State.setReg] at hv
    rw [←hv]
    simpa [cell,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,Nat.mod_eq_of_lt j.isLt] using scores j
  · intro j
    have hr := h.rank
    simp [rank1Start,State.setReg] at hr
    rw [←hr]
    simp

theorem advance_rank (rest : Algebra Word) (cursor : Nat) (hc : cursor < 128) (s : State Word)
    (scores : Scores s) (values rank) (h : Rank1Ready s values rank)
    (hv : ∀ j : Fin 128, values (cell j) = store32 zero32)
    (hr : ∀ j : Fin 128, rank (cell j) = Int.ofNat (min cursor j.val)) :
    Ranking (cursor+1) (rank1Step rest s cursor values rank h).val := by
  obtain ⟨v,k,h'⟩ := rank1StepReady rest s cursor values rank h
  refine ⟨scores,v,k,h',?_,?_⟩
  · have read := h'.values
    simp [rank1Step,State.setReg,h.values] at read
    simpa [←read] using hv
  · intro j
    have read := h'.rank
    simp [rank1Step,State.setReg] at read
    rw [←read]
    have atOther := scores ⟨cursor,hc⟩
    have eqZero : FP.eq .ieeeValue zero32 zero32 = Bool.true := by decide +kernel
    have ltZero : FP.lt .ieeeValue zero32 zero32 = Bool.false := by decide +kernel
    simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,ofFloat,toFloat,cell,Fin.val_zero,Nat.zero_mul,Nat.zero_add,
      Nat.mod_eq_of_lt hc,Fin.val_mk] at *
    simp only [atOther,hv j,hr j,store32,eqZero,ltZero]
    simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, true_and, and_true, false_or]
    by_cases before : cursor < j.val
    · simp [before, Nat.min_eq_left (Nat.succ_le_of_lt before), Nat.min_eq_left (Nat.le_of_lt before), Int.ofNat_eq_natCast]
    · have le : j.val ≤ cursor := by omega
      simp [before,Nat.min_eq_right le,Nat.min_eq_right (Nat.le.step le)]

attribute [local irreducible] rank1Step in
theorem run_rank (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (cap : 32768 ≤ b "parameter0") (h : Ranking 0 s) :
    ∃ t, Trace (model rest) b [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate10] s t ∧ Ranking 128 t ∧ t.mem = s.mem := by
  apply verifyIndexedLoopStmt _ _ _ _ _ Ranking _ s h
  intro cursor t hc valid
  obtain ⟨scores,values,rank,ready,hv,hr⟩ := valid
  let out := rank1Step rest t cursor values rank ready
  exact ⟨out.val,⟨out.property,rank1StepSafe rest t cursor values rank ready b cap⟩,
    advance_rank rest cursor hc t scores values rank ready hv hr,by unfold out rank1Step; rfl⟩

#axiomsClean run_rank
end
end VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow
