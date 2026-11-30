import bench.bug_detection.tasks.moe_capacity_drop.Proofs.FP.Iteration
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SharedOutput

namespace VeriTile.Triton.FP.MoECapacityDrop
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (SampleMemory SharedReady profile sharedStage
  shared_memory matrixScatter_at sharedValue
  sharedGate sharedDown sharedActivation sharedDelta dotOutput xValues singleWord read_word
  x_lane sparse_dot activation_word p32 matrixScatter)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem zero_shared_gate (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem)
    (r : RegionName) (zeroes : ∀ off, mem r off=Cell.mk .bf16 (value16 zero16)) (row : Fin 16) (j : Fin 512) :
    dotOutput rest (xValues mem) (sharedGate mem r) (row,j,PUnit.unit)=value16 zero16 := by
  have x (i : Fin 2048) : xValues mem (row,i,PUnit.unit)=value16 (singleWord one16 i.val) :=
    x_lane mem sample row i
  have k (i : Fin 2048) : sharedGate mem r (i,j,PUnit.unit)=value16 (singleWord zero16 i.val) := by
    simp [sharedGate,zeroes,read_word,singleWord]
  have arithmetic : wordDot 2048 (fun i=>singleWord one16 i.val) (fun i=>singleWord zero16 i.val)=zero32 :=
    sparse_dot 2047 one16 zero16 zero32 (by decide +kernel) zero_add_zero
  have product : dot16 rest (xValues mem) (sharedGate mem r) (row,j,PUnit.unit)=value32 zero32 :=
    (ordered_words rest _ _ row j _ _ x k).trans (congrArg value32 arithmetic)
  unfold dotOutput
  rw [product]
  exact congrArg value16 narrow_zero

theorem zero_shared_delta (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) (col : Fin 2048) :
    sharedDelta rest mem (row,col,PUnit.unit)=value16 zero16 := by
  have activation (i : Fin 512) :
      sharedActivation rest mem (row,i,PUnit.unit)=value16 zero16 := by
    unfold sharedActivation
    rw [zero_shared_gate rest mem sample "shared_gate" sample.sharedGate,
      zero_shared_gate rest mem sample "shared_up" sample.sharedUp]
    exact activation_word rest Bool.false
  have down (i : Fin 512) : sharedDown mem (i,col,PUnit.unit)=value16 zero16 := by
    simp only [sharedDown,sample.sharedDown,read_word]
  have product : dot16 rest (sharedActivation rest mem) (sharedDown mem) (row,col,PUnit.unit)=value32 zero32 :=
    (ordered_words rest _ _ row col _ _ activation down).trans (congrArg value32 (dot_zero 512))
  unfold sharedDelta dotOutput
  rw [product]
  exact congrArg value16 narrow_zero

attribute [local irreducible] matrixScatter sharedStage in
theorem shared_at (rest : Algebra Carrier) (s : State Carrier) (ready : SharedReady s)
    (row : Fin 16) (col : Fin 2048) :
    (sharedStage rest s ready).val.mem "out" (row.val*2048+col.val)=
      Cell.mk .bf16 (sharedValue rest s.mem (row,col,PUnit.unit)) := by
  let payload : TileIndex [16,2048] → Cell Carrier := fun i => Cell.mk .bf16 (sharedValue rest s.mem i)
  have same : (sharedStage rest s ready).val.mem = (matrixScatter "out" payload s).mem :=
    shared_memory rest s ready
  exact (congrArg (fun m => m "out" (row.val * 2048 + col.val)) same).trans
    (matrixScatter_at "out" payload s row col)

attribute [local irreducible] matrixScatter sharedStage in
theorem shared_keeps_word (rest : Algebra Carrier) (s : State Carrier) (ready : SharedReady s)
    (sample : SampleMemory s.mem) (row : Fin 16) (col : Fin 2048) (w : FP.Value .bf16)
    (old : s.mem "out" (row.val*2048+col.val)=Cell.mk .bf16 (value16 w))
    (unchanged : FP.add .ieeeValue w zero16=w) :
    (sharedStage rest s ready).val.mem "out" (row.val*2048+col.val)=Cell.mk .bf16 (value16 w) := by
  rw [shared_at]
  unfold sharedValue
  have idc (a : Carrier) : (profile rest).cast none .bf16 .bf16 a=a := rfl
  have add (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  simp only [old,read_word,zero_shared_delta rest s.mem sample,idc,add,unchanged]

#axiomsClean shared_keeps_word
end
end VeriTile.Triton.FP.MoECapacityDrop
