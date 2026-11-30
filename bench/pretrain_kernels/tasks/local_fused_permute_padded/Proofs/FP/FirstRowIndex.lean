import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.FirstRowRank
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalRoute

namespace VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

def Counted (s : State Word) : Prop :=
  ∃ sel value, Cut1Ready s sel value ∧
    (∀ j : Fin 128, sel (cell j) = decide (j.val = 0)) ∧ value (0,PUnit.unit) = 0

theorem begin_cut (rest : Algebra Word) (s : State Word) (values rank) (ready : Rank1Ready s values rank)
    (hr : ∀ j : Fin 128, rank (cell j) = Int.ofNat (min 128 j.val)) :
    Counted (cut1Setup rest s values rank ready).val := by
  obtain ⟨sel,v,ok⟩ := cut1SetupReady rest s values rank ready
  refine ⟨sel,v,ok,?_,?_⟩
  · intro j
    have read := ok.selected
    simp [cut1Setup,State.setReg] at read
    rw [←read]
    have bound : j.val ≤ 128 := j.isLt.le
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,numericEq,hr j,cell,
      show rank (0,j,PUnit.unit) = Int.ofNat j.val by simpa [Nat.min_eq_right bound] using hr j]
  · have read := ok.value
    simp [cut1Setup,State.setReg] at read
    simp [←read]

theorem advance_cut (rest : Algebra Word) (s : State Word) (cursor : Nat) (sel value)
    (ready : Cut1Ready s sel value) (hs : ∀ j : Fin 128, sel (cell j) = decide (j.val=0))
    (hv : value (0,PUnit.unit) = 0) : Counted (cut1Step rest s cursor sel value ready).val := by
  obtain ⟨next,v,h⟩ := cut1StepReady rest s cursor sel value ready
  refine ⟨next,v,h,?_,?_⟩
  · have read := h.selected
    simp [cut1Step,State.setReg,ready.selected] at read
    simpa [←read] using hs
  · have read := h.value
    simp [cut1Step,State.setReg] at read
    rw [←read]
    have eqs (j : Fin 128) : sel (0,j,PUnit.unit) = decide (j.val=0) := hs j
    simp [TileShape.discreteBoolSum,TileShape.boolCount32,TileShape.insertAxisIndex,bop,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,natLt,eqs,hv]
    have empty {n : Nat} (lanes : Finset (Fin n)) (absent : ∀ j ∈ lanes, False) :
        (4294967296 : Int) ∣ (lanes.card : Int) := by
      simp [Finset.eq_empty_iff_forall_notMem.mpr absent]
    apply empty
    intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨_, atZero, beyond⟩ := hj
    subst j
    exact Nat.not_lt_zero _ beyond

attribute [local irreducible] cut1Step in
theorem run_cut (rest : Algebra Word) (s : State Word) (b : RegionName → Nat) (h : Counted s) :
    ∃ t, Trace (model rest) b [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate11] s t ∧ Counted t ∧ t.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ Counted _ s h
  intro cursor t _ ih
  obtain ⟨sel,value,ready,hs,hv⟩ := ih
  let out := cut1Step rest t cursor sel value ready
  exact ⟨out.val,⟨out.property,cut1StepSafe rest t cursor _ _ ready b⟩,
    advance_cut rest t cursor sel value ready hs hv,by unfold out cut1Step; rfl⟩

attribute [local irreducible] rank1Start cut1Setup publishOriginalIndicesRun in
theorem original_top (rest : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (scores : Scores s) (cap : 32768≤b "parameter0") (dest : 256≤b "vtopk_index") :
    ∃ t, Trace (model rest) b stageOriginal1.surfaceBody s t ∧ (t.mem "vtopk_index" 0).read .int = 0 ∧
      ∀ (q : RegionName) (j : Nat), q≠"vtopk_index" → t.mem q j=s.mem q j := by
  let start := rank1Start rest s
  have first : Trace (model rest) b blockCandidate10 s start.val :=
    ⟨start.property,rank1StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,⟨_,values,rank,ready,_,hr⟩,rankMem⟩ := run_rank rest b start.val cap (begin_rank rest s scores)
  let pick := cut1Setup rest ranked _ _ ready
  have second : Trace (model rest) b blockCandidate11 ranked pick.val :=
    ⟨pick.property,cut1SetupSafe rest ranked _ _ ready b⟩
  obtain ⟨cut,cutTrace,⟨sel,value,chosen,_,hv⟩,cutMem⟩ := run_cut rest pick.val b (begin_cut rest ranked _ _ ready hr)
  let out := publishOriginalIndicesRun rest cut _ _ chosen
  have last : Trace (model rest) b blockOriginal12 cut out.val :=
    ⟨out.property,publishOriginalIndicesSafe rest cut _ _ chosen b dest⟩
  refine ⟨out.val,?_,?_,?_⟩
  · rw [original_rank1_pieces,List.append_assoc,List.append_assoc,List.append_assoc]
    exact first.concat (rankTrace.concat (second.concat (cutTrace.concat last)))
  · unfold out
    simp only [publishOriginalIndicesRun]
    rw [PointwiseScratch.dense_at 256 "vtopk_index" _ _ _ (by decide)]
    exact hv
  · intro q j away
    have startMem : start.val.mem=s.mem := by unfold start rank1Start; rfl
    have pickMem : pick.val.mem=ranked.mem := by unfold pick cut1Setup; rfl
    exact (publishOriginalIndicesFrame rest cut _ _ chosen q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (cutMem.trans (pickMem.trans (rankMem.trans startMem))))

#axiomsClean original_top
end
end VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow
