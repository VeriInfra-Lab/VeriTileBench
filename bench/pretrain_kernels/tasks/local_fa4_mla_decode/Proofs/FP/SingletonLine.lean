import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixAddresses

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def singletonLine (cols : Nat) (rowKey colKey groupKey : RegName) (groups extent stride : Nat) :
    Op .nat [1,cols] :=
  .add .nat (.consSame (.consL .nil)) (rowsWithBase 1 rowKey groupKey groups extent stride)
    (.expandDim 0 (.ref .nat [cols] colKey))

theorem singleton_line_eval (M : Algebra Word) {precision : Option ComputeDType} (s : State Word) (cols : Nat)
    (rowKey colKey groupKey : RegName) (groups extent stride g : Nat)
    (row : s.regs .nat [1] rowKey=some (fun i=>i.1.val))
    (col : s.regs .nat [cols] colKey=some (fun i=>i.1.val))
    (group : s.regs .nat [] groupKey=some (fun _=>g)) :
    FP.Structural.evalOp M precision (singletonLine cols rowKey colKey groupKey groups extent stride) s=
      some (fun i=>g%groups*extent+i.1.val*stride+i.2.1.val) := by
  have groupVal : FP.Structural.evalOp M precision (groupBase groupKey groups extent) s=some (fun _=>g%groups*extent) := by
    simp only [groupBase,FP.Structural.evalOp.eq_33,FP.Structural.evalOp.eq_96,FP.Structural.evalOp.eq_9,FP.Structural.evalOp.eq_3,group,Option.bind,
      numeric,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex]
    rfl
  have rowVal : FP.Structural.evalOp M none
      (.mul .nat .scalarR (.expandDim 1 (.ref .nat [1] rowKey)) (.constNat stride)) s=
      some (fun i=>i.1.val*stride) := by
    rw [FP.Structural.evalOp.eq_33]
    erw [FP.Structural.evalOp.eq_122 M precision s [1] 1 (.ref .nat [1] rowKey),FP.Structural.evalOp.eq_9,row,FP.Structural.evalOp.eq_3]
    rfl
  have fullRows : FP.Structural.evalOp M precision (rowsWithBase 1 rowKey groupKey groups extent stride) s=
      some (fun i=>g%groups*extent+i.1.val*stride) := by
    simp only [rowsWithBase,FP.Structural.evalOp.eq_31,groupVal,rowVal,Option.bind,numeric,bop,
      Broadcast.leftIndex,Broadcast.rightIndex]
    erw [rowVal] <;> rfl
  have colVal : FP.Structural.evalOp M precision (.expandDim 0 (.ref .nat [cols] colKey)) s=
      some (fun i=>i.2.1.val) := by
    erw [FP.Structural.evalOp.eq_122 M precision s [cols] 0 (.ref .nat [cols] colKey),FP.Structural.evalOp.eq_9,col]
    rfl
  simp only [singletonLine,FP.Structural.evalOp.eq_31,fullRows,colVal,Option.bind,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  erw [colVal] <;> rfl

theorem singleton_line_safe (M : Algebra Word) {precision : Option ComputeDType} (b : RegionName→Nat) (s : State Word) (cols : Nat)
    (rowKey colKey groupKey : RegName) (groups extent stride : Nat) :
    Safety.safeOp M precision b s (singletonLine cols rowKey colKey groupKey groups extent stride) := by
  have sr : Safety.safeOp M precision b s (.expandDim 1 (.ref .nat [1] rowKey)) := by
    rw [Safety.safeOp.eq_102 M precision b s [1] 1 (.ref .nat [1] rowKey),Safety.safeOp.eq_9]
    trivial
  have sc : Safety.safeOp M precision b s (.expandDim 0 (.ref .nat [cols] colKey)) := by
    rw [Safety.safeOp.eq_102 M precision b s [cols] 0 (.ref .nat [cols] colKey),Safety.safeOp.eq_9]
    trivial
  simp only [singletonLine,rowsWithBase,groupBase,Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_34,
    Safety.safeOp.eq_3,Safety.safeOp.eq_9,sr,sc,and_self]
  exact ⟨⟨trivial,sr,trivial⟩,sc⟩

#axiomsClean singleton_line_eval
#axiomsClean singleton_line_safe
end
end VeriTile.Triton.FP.FA4MLA.Decode
