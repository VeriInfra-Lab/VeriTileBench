import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.RankCutoff
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.ScatterRoute

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def IndicesZero (s : State Word) : Prop :=
  ∀ i : Fin 256, (s.mem "vtopk_index" i.val).read .int=0

theorem original_rank1_pieces : stageOriginal1.surfaceBody =
    blockCandidate10 ++ [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate10] ++
    blockCandidate11 ++ [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate11] ++
    blockOriginal12 := rfl

attribute [local irreducible] rank1Start cut1Setup publishOriginalIndicesRun in
theorem original_top_one (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (scores : ZeroScores s) (cap : 32768≤b "parameter0") (dest : 256≤b "vtopk_index") :
    ∃ t, Trace (model rest) b stageOriginal1.surfaceBody s t ∧ IndicesZero t ∧
      ∀ (q : RegionName) (j : Nat), q≠"vtopk_index" → t.mem q j=s.mem q j := by
  let start := rank1Start rest s
  have first : Trace (model rest) b blockCandidate10 s start.val :=
    ⟨start.property,rank1StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,progress,rankMem⟩ := rank_loop_counts rest start.val b cap (rank_start_counts rest s scores)
  let pick := cut1Setup rest ranked _ _ progress.2
  have second : Trace (model rest) b blockCandidate11 ranked pick.val :=
    ⟨pick.property,cut1SetupSafe rest ranked _ _ progress.2 b⟩
  obtain ⟨cut,cutTrace,chosen,cutMem⟩ := cutoff_loop_zero rest pick.val b (choose_first rest ranked progress)
  let out := publishOriginalIndicesRun rest cut _ _ chosen
  have last : Trace (model rest) b blockOriginal12 cut out.val :=
    ⟨out.property,publishOriginalIndicesSafe rest cut _ _ chosen b dest⟩
  refine ⟨out.val,?_,?_,?_⟩
  · rw [original_rank1_pieces,List.append_assoc,List.append_assoc,List.append_assoc]
    exact first.concat (rankTrace.concat (second.concat (cutTrace.concat last)))
  · intro j
    unfold out
    simp only [publishOriginalIndicesRun]
    rw [PointwiseScratch.dense_at 256 "vtopk_index" _ _ _ j.isLt]
    rfl
  · intro q j away
    have startMem : start.val.mem=s.mem := by unfold start rank1Start; rfl
    have pickMem : pick.val.mem=ranked.mem := by unfold pick cut1Setup; rfl
    exact (publishOriginalIndicesFrame rest cut _ _ chosen q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (cutMem.trans (pickMem.trans (rankMem.trans startMem))))

def chosenRoute (i : TileIndex [32768]) : Bool := decide (i.1.val%128=0)

structure RouteAt (cursor : Nat) (s : State Word) : Prop where
  indices : IndicesZero s
  ready : ∃ value, Loop2Ready s value ∧ (cursor=0 → value=(fun _=>Bool.false)) ∧ (cursor=1 → value=chosenRoute)

theorem scatter_route_step (rest : Algebra Word) (s : State Word) (value : Values Word .bool [32768])
    (ready : Loop2Ready s value) (initial : value=(fun _=>Bool.false)) (indices : IndicesZero s) :
    Loop2Ready (stepLoop2 rest s 0 value ready).val chosenRoute := by
  constructor
  · simp [stepLoop2,State.setReg,ready.line]
  · simp [stepLoop2,State.setReg]
    funext i
    have off : i.1.val/128%256<256 := Nat.mod_lt _ (by decide)
    have zero := indices ⟨i.1.val/128%256,off⟩
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,zero,chosenRoute]
    simp only [initial,Bool.or_false]
    congr 1
    erw [←Int.natCast_mod i.1.val 128]
    apply propext
    change ((0:Int)=Int.ofNat (i.1.val%128)) ↔ i.1.val%128=0
    rw [eq_comm (a:=(0:Int))]
    exact Int.natCast_eq_zero

attribute [local irreducible] startLoop2 stepLoop2 finishLoop2 in
theorem original_scatter_first (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (indices : IndicesZero s) (cap : 256≤b "vtopk_index") (dest : 32768≤b "vscatter") :
    ∃ t, Trace (model rest) b stageOriginal2.surfaceBody s t ∧
      t.mem "vscatter" 0=Cell.mk .bool Bool.true ∧ ∀ (q : RegionName) (j : Nat), q≠"vscatter" → t.mem q j=s.mem q j := by
  let start := startLoop2 rest s
  have first : Trace (model rest) b blockOriginal20 s start.val :=
    ⟨start.property,startLoop2_safe rest s b⟩
  have startMem : start.val.mem=s.mem := by unfold start startLoop2; rfl
  have base : RouteAt 0 start.val := by
    refine ⟨?_,?_⟩
    · intro j
      rw [startMem]
      exact indices j
    · refine ⟨(fun _=>Bool.false),?_,(fun _=>rfl),?_⟩
      · constructor <;> simp [start,startLoop2,State.setReg]
      · intro impossible
        omega
  have next (i : Nat) (u : State Word) (h : i<1) (inv : RouteAt i u) :
      ∃ v, Trace (model rest) b loopOriginal20 (u.setReg "r2_lane" .nat [] (fun _=>i)) v ∧
        RouteAt (i+1) v ∧ v.mem=u.mem := by
    obtain (rfl : i=0) := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    obtain ⟨value,ready,zero,_⟩ := inv.ready
    let out := stepLoop2 rest u 0 value ready
    have mem : out.val.mem=u.mem := by unfold out stepLoop2; rfl
    refine ⟨out.val,⟨out.property,stepLoop2_safe rest u 0 value ready b h cap⟩,⟨?_,?_⟩,mem⟩
    · intro j
      rw [mem]
      exact inv.indices j
    · refine ⟨chosenRoute,scatter_route_step rest u value ready (zero rfl) inv.indices,?_,fun _=>rfl⟩
      intro impossible
      omega
  obtain ⟨mid,through,final,midMem⟩ := verifyIndexedLoopStmt (model rest) b "r2_lane" 1 loopOriginal20 RouteAt next start.val base
  obtain ⟨value,ready,_,calcValue⟩ := final.ready
  have known := calcValue rfl
  subst value
  let out := finishLoop2 rest mid chosenRoute ready
  have finish : Trace (model rest) b blockOriginal21 mid out.val :=
    ⟨out.property,finishLoop2_safe rest mid _ ready b dest⟩
  refine ⟨out.val,?_,?_,?_⟩
  · rw [piecesOriginal2]
    exact (first.concat through).concat finish
  · unfold out
    simp only [finishLoop2]
    rw [PointwiseScratch.dense_at 32768 "vscatter" _ _ _ (by decide)]
    rfl
  · intro q j away
    exact (finishLoop2_frame rest mid _ ready q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (midMem.trans startMem))

#axiomsClean original_top_one
#axiomsClean original_scatter_first
end
end VeriTile.Triton.FP.FusedPermutePaddedPair
