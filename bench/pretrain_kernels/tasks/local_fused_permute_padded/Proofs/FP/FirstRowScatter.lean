import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalRoute
namespace VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def Route (cursor : Nat) (s : State Word) : Prop :=
  (s.mem "vtopk_index" 0).read .int = 0 ∧
  ∃ value, Loop2Ready s value ∧ (cursor = 1 → value (0,PUnit.unit) = Bool.true)

theorem advance (rest : Algebra Word) (s : State Word) (indices : (s.mem "vtopk_index" 0).read .int = 0)
    (value) (ready : Loop2Ready s value) : Route 1 (stepLoop2 rest s 0 value ready).val := by
  obtain ⟨next,ok⟩ := stepLoop2_ready rest s 0 value ready
  refine ⟨indices,next,ok,?_⟩
  intro _
  have read := ok.value
  simp [stepLoop2,State.setReg] at read
  rw [←read]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,indices]

attribute [local irreducible] startLoop2 stepLoop2 finishLoop2 in
theorem original_scatter (rest : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (indices : (s.mem "vtopk_index" 0).read .int = 0) (cap : 256≤b "vtopk_index") (dest : 32768≤b "vscatter") :
    ∃ t, Trace (model rest) b stageOriginal2.surfaceBody s t ∧
      t.mem "vscatter" 0=Cell.mk .bool Bool.true ∧ ∀ (q : RegionName) (j : Nat), q≠"vscatter" → t.mem q j=s.mem q j := by
  let start := startLoop2 rest s
  have first : Trace (model rest) b blockOriginal20 s start.val :=
    ⟨start.property,startLoop2_safe rest s b⟩
  have startMem : start.val.mem=s.mem := by unfold start startLoop2; rfl
  obtain ⟨value,ready⟩ := startLoop2_ready rest s
  have base : Route 0 start.val :=
    ⟨by rw [startMem]; exact indices,value,ready,fun h => by omega⟩
  have next (i : Nat) (u : State Word) (h : i<1) (inv : Route i u) :
      ∃ v, Trace (model rest) b loopOriginal20 (u.setReg "r2_lane" .nat [] (fun _=>i)) v ∧
        Route (i+1) v ∧ v.mem=u.mem := by
    obtain (rfl : i=0) := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    obtain ⟨ix,v,hv,_⟩ := inv
    let out := stepLoop2 rest u 0 v hv
    exact ⟨out.val,⟨out.property,stepLoop2_safe rest u 0 v hv b h cap⟩,
      advance rest u ix v hv,by unfold out stepLoop2; rfl⟩
  obtain ⟨mid,through,⟨_,v,hv,cell⟩,midMem⟩ := verifyIndexedLoopStmt (model rest) b "r2_lane" 1 loopOriginal20 Route next start.val base
  let out := finishLoop2 rest mid v hv
  have finish : Trace (model rest) b blockOriginal21 mid out.val :=
    ⟨out.property,finishLoop2_safe rest mid _ hv b dest⟩
  refine ⟨out.val,?_,?_,?_⟩
  · rw [piecesOriginal2]
    exact (first.concat through).concat finish
  · unfold out
    simp only [finishLoop2]
    rw [PointwiseScratch.dense_at 32768 "vscatter" _ _ _ (by decide)]
    exact congrArg (Cell.mk .bool) (cell rfl)
  · intro q j away
    exact (finishLoop2_frame rest mid _ hv q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (midMem.trans startMem))

#axiomsClean original_scatter
end
end VeriTile.Triton.FP.FusedPermutePaddedPair.FirstRow
