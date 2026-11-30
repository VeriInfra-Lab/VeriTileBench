import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal9
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.DenseOriginal11
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.ScatterWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

private theorem zero_at (rest : Algebra Value32) (n : Nat) (s : State Value32) (i : Fin n) :
    ((runOriginal9 rest n s).val.mem "vto_copy" i.val).read .int=0 := by
  simp only [runOriginal9]
  rw [PointwiseScratch.dense_at n "vto_copy" _ _ _ i.isLt]
  rfl

attribute [local irreducible] runOriginal9 in
private theorem setupZeroAt (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (n : Nat) (fit : n≤32768) (cap : n≤b "vto_copy") :
    ∃ x, Trace (selected rest) b (widthOriginal9 n).surfaceBody s x ∧
      Frames [("vto_copy",n)] s x ∧
      (∀ i : Fin n, (x.mem "vto_copy" i.val).read .int=0) := by
  let x := runOriginal9 rest n s
  refine ⟨x.val,⟨x.property,safeOriginal9 rest n s b fit cap⟩,?_,zero_at rest n s⟩
  intro r i ext
  exact frameOriginal9 rest n s r i (ext ("vto_copy",n) (by simp))

theorem setupZero (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32) (cap : 32768≤b "vto_copy") :
    ∃ x, Trace (selected rest) b original9.surfaceBody s x ∧ Frames [("vto_copy",32768)] s x ∧
      (∀ i : Fin 32768, (x.mem "vto_copy" i.val).read .int=0) := by
  rw [←widthOriginal9_exact]
  exact setupZeroAt rest b s 32768 (Nat.le_refl _) cap

private theorem mask_converted (rest : Algebra Value32) (n : Nat) (s : State Value32) (i : Fin n)
    (fit : n≤32768) (indices : SelectedIndex)
    (read : (s.mem "vscatter" i.val).read .int=selectionWord (picked indices i.val 16)) :
    (runOriginal11 rest n s).val.mem "vto_copy_1" i.val=Cell.mk .bool (picked indices i.val 16) := by
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at n "vto_copy_1" _ _ _ i.isLt]
  have bound := i.isLt.trans_le fit
  have address : i.val/128%256*128+i.val%128=i.val := by omega
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,address,read]
  exact congrArg (Cell.mk .bool) (selectionWord_not_zero _)

attribute [local irreducible] runOriginal11 in
private theorem maskConversionAt (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (n : Nat) (fit : n≤32768) (indices : SelectedIndex) (read : 32768≤b "vscatter")
    (cap : n≤b "vto_copy_1")
    (same : ∀ i : Fin n, (s.mem "vscatter" i.val).read .int=selectionWord (picked indices i.val 16)) :
    ∃ x, Trace (selected rest) b (widthOriginal11 n).surfaceBody s x ∧ Frames [("vto_copy_1",n)] s x ∧
      (∀ i : Fin n, x.mem "vto_copy_1" i.val=Cell.mk .bool (picked indices i.val 16)) := by
  let x := runOriginal11 rest n s
  refine ⟨x.val,⟨x.property,safeOriginal11 rest n s b read fit cap⟩,?_,?_⟩
  · intro r i ext
    exact frameOriginal11 rest n s r i (ext ("vto_copy_1",n) (by simp))
  · intro i
    exact mask_converted rest n s i fit indices (same i)

theorem maskConversion (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (indices : SelectedIndex) (read : 32768≤b "vscatter") (cap : 32768≤b "vto_copy_1")
    (same : ∀ i : Fin 32768, (s.mem "vscatter" i.val).read .int=selectionWord (picked indices i.val 16)) :
    ∃ x, Trace (selected rest) b original11.surfaceBody s x ∧ Frames [("vto_copy_1",32768)] s x ∧
      (∀ i : Fin 32768, x.mem "vto_copy_1" i.val=Cell.mk .bool (picked indices i.val 16)) := by
  rw [←widthOriginal11_exact]
  exact maskConversionAt rest b s 32768 (Nat.le_refl _) indices read cap same

#axiomsClean setupZero
#axiomsClean maskConversion
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
