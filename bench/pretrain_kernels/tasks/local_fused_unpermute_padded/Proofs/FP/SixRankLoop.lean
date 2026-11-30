import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.SixRanks
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Scores
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.IndexedLoop

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile.Triton.FP.FusedPermutePaddedPair (verifyIndexedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false

abbrev token (i : Fin 1536) : Nat := i.val / 6 % 256
abbrev lane (i : Fin 1536) : Nat := i.val % 6

def Scores (s : State Word) : Prop :=
  ∀ (row e : Nat), e < 128 → (s.mem "parameter0" (row*128+e)).read .real = word row e

def values (i : TileIndex [1536,128]) : Word := word (token i.1) i.2.1.val
def ranks (cursor : Nat) (i : TileIndex [1536,128]) : Int := ranking (token i.1) cursor i.2.1.val

def Ranked (c : Nat) (s : State Word) : Prop := Scores s ∧ Rank0Ready s values (ranks c)

theorem begin_rank (rest : Algebra Word) (s : State Word) (hs : Scores s) :
    Ranked 0 (rank0Start rest s).val := by
  refine ⟨hs,?_,?_,?_,?_⟩
  · simp [rank0Start,State.setReg]
  · simp [rank0Start,State.setReg]
  · simp [rank0Start,State.setReg]
    funext i
    simpa [values,token,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,Nat.mod_eq_of_lt i.2.1.isLt] using hs (token i.1) i.2.1.val i.2.1.isLt
  · simp [rank0Start,State.setReg]
    funext i
    simp [ranks,rankZero]

theorem step_rank (rest : Algebra Word) (cursor : Nat) (s : State Word) (hc : cursor < 128)
    (h : Ranked cursor s) : Ranked (cursor+1) (rank0Step rest s cursor _ _ h.2).val := by
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_,?_,?_,?_⟩
  · simp [rank0Step,State.setReg,h.rows]
  · simp [rank0Step,State.setReg,h.lanes]
  · simp [rank0Step,State.setReg,h.values]
  · simp [rank0Step,State.setReg]
    funext i
    have actual := hs (token i.1) cursor hc
    simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,ofFloat,toFloat,values,ranks,Nat.mod_eq_of_lt hc,
      word,store32,token,rankStep] at *
    simp only [actual,word,store32,equalEncoded,lessEncoded]
    cases h1 : fav (i.1.val / 6 % 256) cursor <;> cases h2 : fav (i.1.val / 6 % 256) i.2.1.val <;>
      simp [h1,h2]

attribute [local irreducible] rank0Step in
theorem loop_rank (rest : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (cap : 32768 ≤ b "parameter0") (h : Ranked 0 s) :
    ∃ t, Trace (model rest) b [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate00] s t ∧ Ranked 128 t ∧ t.mem = s.mem := by
  apply verifyIndexedLoopStmt _ _ _ _ _ Ranked _ s h
  intro cursor t hc ih
  let out := rank0Step rest t cursor _ _ ih.2
  exact ⟨out.val,⟨out.property,rank0StepSafe rest t cursor _ _ ih.2 b cap⟩,
    step_rank rest cursor t hc ih,by unfold out rank0Step; rfl⟩

#axiomsClean loop_rank
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
