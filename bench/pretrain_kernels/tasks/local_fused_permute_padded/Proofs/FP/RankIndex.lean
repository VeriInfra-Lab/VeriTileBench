import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.IndexedLoop
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.RankTail1

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FusedPermutePair
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def ZeroScores (s : State Word) : Prop :=
  ∀ addr, (s.mem "parameter0" addr).read .real=store32 zero32

def RankAt (cursor : Nat) (s : State Word) : Prop :=
  ZeroScores s ∧ Rank1Ready s (fun _=>store32 zero32) (fun i=>Int.ofNat (min cursor i.2.1.val))

theorem rank_start_counts (rest : Algebra Word) (s : State Word) (scores : ZeroScores s) :
    RankAt 0 (rank1Start rest s).val := by
  refine ⟨scores,⟨?_,?_,?_,?_⟩⟩
  all_goals
    simp [rank1Start,State.setReg,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,integralMod,ZeroScores, scores]
  funext i
  exact scores _

theorem rank_step_counts (rest : Algebra Word) (cursor : Nat) (s : State Word)
    (ready : RankAt cursor s) :
    let out := rank1Step rest s cursor _ _ ready.2
    RankAt (cursor+1) out.val := by
  obtain ⟨scores,ready⟩ := ready
  have atZero : ∀ addr, (s.mem "parameter0" addr).read .real=store32 zero32 := scores
  have equalZero : FP.eq .ieeeValue zero32 zero32 = Bool.true := by decide +kernel
  have ltZero : FP.lt .ieeeValue zero32 zero32 = Bool.false := by decide +kernel
  refine ⟨scores,⟨?_,?_,?_,?_⟩⟩
  · simp [rank1Step,State.setReg,ready.rows]
  · simp [rank1Step,State.setReg,ready.lanes]
  · simp [rank1Step,State.setReg,ready.values]
  · simp [rank1Step,State.setReg,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,integralMod,ofFloat,toFloat,atZero,store32,equalZero,ltZero]
    funext i
    simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,atZero,store32,equalZero,ltZero]
    split
    · rename_i active
      have before : cursor + 1 ≤ i.2.1.val := Nat.succ_le_of_lt active
      have afterCast : (cursor : Int) + 1 ≤ (i.2.1.val : Int) := by exact_mod_cast before
      have beforeCast : (cursor : Int) ≤ (i.2.1.val : Int) := by omega
      rw [min_eq_left beforeCast, min_eq_left afterCast]
    · rename_i inactive
      have before : i.2.1.val ≤ cursor := Nat.le_of_not_gt inactive
      have beforeCast : (i.2.1.val : Int) ≤ (cursor : Int) := by exact_mod_cast before
      have afterCast : (i.2.1.val : Int) ≤ (cursor : Int) + 1 := by omega
      rw [min_eq_right beforeCast, min_eq_right afterCast, add_zero]

attribute [local irreducible] rank1Step in
theorem rank_loop_counts (rest : Algebra Word) (s : State Word) (bounds : RegionName→Nat)
    (cap : 32768≤bounds "parameter0") (ready : RankAt 0 s) :
    ∃ out, Trace (model rest) bounds [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate10] s out ∧ RankAt 128 out ∧ out.mem=s.mem := by
  apply verifyIndexedLoopStmt _ _ _ _ _ RankAt _ s ready
  intro i t _ next
  let out := rank1Step rest t i _ _ next.2
  exact ⟨out.val,⟨out.property,rank1StepSafe rest t i _ _ next.2 bounds cap⟩,
    rank_step_counts rest i t next,by unfold out rank1Step; rfl⟩

#axiomsClean rank_start_counts
#axiomsClean rank_step_counts
#axiomsClean rank_loop_counts
end
end VeriTile.Triton.FP.FusedPermutePaddedPair
