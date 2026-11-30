import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.IndexedLoop
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopOriginal10
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopOriginal13

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange


def Cumsum10Head (cursor : Nat) (t : State Word) : Prop :=
  ∃ v, LoopOriginal10Ready t v ∧ v ((0 : Fin 128),PUnit.unit) =
    if cursor=0 then 0 else (t.mem "vmul_1" 0).read .int

theorem head10_step (rest : Algebra Word) (t : State Word) (cursor : Nat) (v : Values Word .int [128])
    (ready : LoopOriginal10Ready t v) (head : v ((0 : Fin 128),PUnit.unit) =
      if cursor=0 then 0 else (t.mem "vmul_1" 0).read .int) :
    Cumsum10Head (cursor+1) (stepLoopOriginal10 rest t cursor v ready).val := by
  obtain ⟨next,h⟩ := stepLoopOriginal10_ready rest t cursor v ready
  refine ⟨next,h,?_⟩
  have updated := h.value
  simp [stepLoopOriginal10,State.setReg] at updated
  rw [←updated]
  by_cases first : cursor=0
  · subst cursor
    simpa [stepLoopOriginal10,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,numeric,numericLe,natLe,head]
  · have positive : 0<cursor := Nat.pos_of_ne_zero first
    simpa [stepLoopOriginal10,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,numeric,numericLe,natLe,head,first,show ¬cursor≤0 by omega]

attribute [local irreducible] startLoopOriginal10 stepLoopOriginal10 finishLoopOriginal10 in
theorem original_cumsum10_first (rest : Algebra Word) (s0 : State Word) (b : RegionName→Nat)
    (input : 128≤b "vmul_1") (output : 128≤b "vcumsum_2") :
    ∃ t, Trace (model rest) b stageOriginal10.surfaceBody s0 t ∧
      t.mem "vcumsum_2" 0=Cell.mk .int ((s0.mem "vmul_1" 0).read .int) ∧
      ∀ (q : RegionName) (j : Nat), q≠"vcumsum_2" → t.mem q j=s0.mem q j := by
  let start := startLoopOriginal10 rest s0
  have enter : Trace (model rest) b blockOriginal100 s0 start.val :=
    ⟨start.property,startLoopOriginal10_safe rest s0 b⟩
  have base : Cumsum10Head 0 start.val := by
    refine ⟨(fun _=>0),?_,rfl⟩
    constructor <;> simp [start,startLoopOriginal10,State.setReg]
  have next (i0 : Nat) (t : State Word) (h : i0<128) (p : Cumsum10Head i0 t) :
      ∃ u, Trace (model rest) b loopOriginal100 (t.setReg "r10_lane" .nat [] (fun _=>i0)) u ∧
        Cumsum10Head (i0+1) u ∧ u.mem=t.mem := by
    obtain ⟨value,ready,head⟩ := p
    let u := stepLoopOriginal10 rest t i0 value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal10_safe rest t i0 value ready b h input⟩,
      head10_step rest t i0 value ready head,by unfold u stepLoopOriginal10; rfl⟩
  obtain ⟨mid,through,⟨value,ready,head⟩,mem⟩ :=
    verifyIndexedLoopStmt (model rest) b "r10_lane" 128 loopOriginal100 Cumsum10Head next start.val base
  let out := finishLoopOriginal10 rest mid value ready
  have finish : Trace (model rest) b blockOriginal101 mid out.val :=
    ⟨out.property,finishLoopOriginal10_safe rest mid value ready b output⟩
  have startMem : start.val.mem=s0.mem := by unfold start startLoopOriginal10; rfl
  refine ⟨out.val,?_,?_,?_⟩
  · rw [piecesOriginal10]
    exact (enter.concat through).concat finish
  · unfold out
    simp only [finishLoopOriginal10]
    rw [PointwiseScratch.dense_at 128 "vcumsum_2" _ _ _ (by decide)]
    change Cell.mk .int (value ((0 : Fin 128),PUnit.unit))=_
    rw [head,if_neg (by decide : 128≠0),mem,startMem]
  · intro q j away
    exact (finishLoopOriginal10_frame rest mid value ready q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (mem.trans startMem))

#axiomsClean original_cumsum10_first

def Cumsum13Head (cursor : Nat) (t : State Word) : Prop :=
  ∃ v, LoopOriginal13Ready t v ∧ v ((0 : Fin 32768),PUnit.unit) =
    if cursor=0 then 0 else (t.mem "vto_copy_7" 0).read .int

theorem head13_step (rest : Algebra Word) (t : State Word) (cursor : Nat) (v : Values Word .int [32768])
    (ready : LoopOriginal13Ready t v) (head : v ((0 : Fin 32768),PUnit.unit) =
      if cursor=0 then 0 else (t.mem "vto_copy_7" 0).read .int) :
    Cumsum13Head (cursor+1) (stepLoopOriginal13 rest t cursor v ready).val := by
  obtain ⟨next,h⟩ := stepLoopOriginal13_ready rest t cursor v ready
  refine ⟨next,h,?_⟩
  have updated := h.value
  simp [stepLoopOriginal13,State.setReg] at updated
  rw [←updated]
  by_cases first : cursor=0
  · subst cursor
    simpa [stepLoopOriginal13,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,numeric,numericLe,natLe,head]
  · have positive : 0<cursor := Nat.pos_of_ne_zero first
    simpa [stepLoopOriginal13,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
      integralMod,integralFloorDiv,numeric,numericLe,natLe,head,first,show ¬cursor≤0 by omega]

attribute [local irreducible] startLoopOriginal13 stepLoopOriginal13 finishLoopOriginal13 in
theorem original_cumsum13_first (rest : Algebra Word) (s0 : State Word) (b : RegionName→Nat)
    (input : 32768≤b "vto_copy_7") (output : 32768≤b "vcumsum_3") :
    ∃ t, Trace (model rest) b stageOriginal13.surfaceBody s0 t ∧
      t.mem "vcumsum_3" 0=Cell.mk .int ((s0.mem "vto_copy_7" 0).read .int) ∧
      ∀ (q : RegionName) (j : Nat), q≠"vcumsum_3" → t.mem q j=s0.mem q j := by
  let start := startLoopOriginal13 rest s0
  have enter : Trace (model rest) b blockOriginal130 s0 start.val :=
    ⟨start.property,startLoopOriginal13_safe rest s0 b⟩
  have base : Cumsum13Head 0 start.val := by
    refine ⟨(fun _=>0),?_,rfl⟩
    constructor <;> simp [start,startLoopOriginal13,State.setReg]
  have next (i0 : Nat) (t : State Word) (h : i0<256) (p : Cumsum13Head i0 t) :
      ∃ u, Trace (model rest) b loopOriginal130 (t.setReg "r13_lane" .nat [] (fun _=>i0)) u ∧
        Cumsum13Head (i0+1) u ∧ u.mem=t.mem := by
    obtain ⟨value,ready,head⟩ := p
    let u := stepLoopOriginal13 rest t i0 value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal13_safe rest t i0 value ready b h input⟩,
      head13_step rest t i0 value ready head,by unfold u stepLoopOriginal13; rfl⟩
  obtain ⟨mid,through,⟨value,ready,head⟩,mem⟩ :=
    verifyIndexedLoopStmt (model rest) b "r13_lane" 256 loopOriginal130 Cumsum13Head next start.val base
  let out := finishLoopOriginal13 rest mid value ready
  have finish : Trace (model rest) b blockOriginal131 mid out.val :=
    ⟨out.property,finishLoopOriginal13_safe rest mid value ready b output⟩
  have startMem : start.val.mem=s0.mem := by unfold start startLoopOriginal13; rfl
  refine ⟨out.val,?_,?_,?_⟩
  · rw [piecesOriginal13]
    exact (enter.concat through).concat finish
  · unfold out
    simp only [finishLoopOriginal13]
    rw [PointwiseScratch.dense_at 32768 "vcumsum_3" _ _ _ (by decide)]
    change Cell.mk .int (value ((0 : Fin 32768),PUnit.unit))=_
    rw [head,if_neg (by decide : 256≠0),mem,startMem]
  · intro q j away
    exact (finishLoopOriginal13_frame rest mid value ready q j (Or.inl away)).trans
      (congrArg (fun m=>m q j) (mem.trans startMem))

#axiomsClean original_cumsum13_first
end
end VeriTile.Triton.FP.FusedPermutePaddedPair
