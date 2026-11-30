import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.SixRankLoop
namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile.Triton.FP.FusedPermutePaddedPair (verifyIndexedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

def target (i : Fin 1536) : Fin 128 :=
  ⟨wanted (token i) (lane i),wantedBound _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))⟩

def selected (i : TileIndex [1536,128]) : Bool := decide (i.2.1.val = (target i.1).val)
def count (c : Nat) (i : TileIndex [1536]) : Int := (min c (target i.1).val : Nat)
def Cut (c : Nat) (s : State Word) : Prop := Cut0Ready s selected (count c)

theorem begin_cut (rest : Algebra Word) (s : State Word) (h : Ranked 128 s) :
    Cut 0 (cut0Setup rest s _ _ h.2).val := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [cut0Setup,State.setReg,h.2.rows]
  · simp [cut0Setup,State.setReg,h.2.lanes]
  · simp [cut0Setup,State.setReg]
    funext i
    have choose := rankSelect (token i.1) (lane i.1) i.2.1.val
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) i.2.1.isLt
    simp [ranks,selected,target,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,numericEq,integralMod,choose,token,lane] at *
    exact choose
  · simp [cut0Setup,State.setReg]
    funext i
    simp [count]

private theorem card_after (t : Fin 128) (c : Nat) :
    ((Finset.univ.filter fun j : Fin 128 => j.val = t.val ∧ c < j.val).card : Int) =
      if c < t.val then 1 else 0 := by
  by_cases lt : c < t.val
  · have s : (Finset.univ.filter fun j : Fin 128 => j.val=t.val ∧ c<j.val) = {t} := by
      ext j
      simp [Fin.ext_iff,lt]
      omega
    simp [s,lt]
  · have s : (Finset.univ.filter fun j : Fin 128 => j.val=t.val ∧ c<j.val) = ∅ := by
      ext j
      simp
      omega
    simp [s,lt]

theorem step_cut (rest : Algebra Word) (s : State Word) (c : Nat) (h : Cut c s) :
    Cut (c+1) (cut0Step rest s c _ _ h).val := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [cut0Step,State.setReg,h.rows]
  · simp [cut0Step,State.setReg,h.lanes]
  · simp [cut0Step,State.setReg,h.selected]
  · simp [cut0Step,State.setReg]
    funext i
    simp [selected,TileShape.discreteBoolSum,TileShape.boolCount32,TileShape.insertAxisIndex,bop,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,natLt,count]
    have card := card_after (target i.1) c
    change min (c:Int) ((target i.1).val:Int) + (((Finset.univ.filter fun j : Fin 128 => j.val = (target i.1).val ∧ c < j.val).card : Int) % 4294967296) = _
    rw [card]
    split <;> omega

attribute [local irreducible] cut0Step in
theorem loop_cut (rest : Algebra Word) (s : State Word) (b : RegionName → Nat) (h : Cut 0 s) :
    ∃ t, Trace (model rest) b [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate01] s t ∧ Cut 128 t ∧ t.mem = s.mem := by
  apply verifyIndexedLoopStmt _ _ _ _ _ Cut _ s h
  intro cursor t hc ih
  let out := cut0Step rest t cursor _ _ ih
  exact ⟨out.val,⟨out.property,cut0StepSafe rest t cursor _ _ ih b⟩,
    step_cut rest t cursor ih,by unfold out cut0Step; rfl⟩

#axiomsClean begin_cut
#axiomsClean loop_cut
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
