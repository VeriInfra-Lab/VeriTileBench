import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def matrixAdd (a b : Op .nat [rows,cols]) : Op .nat [rows,cols] :=
  .add .nat (.consSame (.consSame .nil)) a b

def matrixScale (a : Op .nat [rows,cols]) (n : Nat) : Op .nat [rows,cols] :=
  .mul .nat .scalarR a (.constNat n)

def matrixQuot (a : Op .nat [rows,cols]) (n : Nat) : Op .nat [rows,cols] :=
  .div .nat .scalarR a (.constNat n)

def matrixRem (a : Op .nat [rows,cols]) (n : Nat) : Op .nat [rows,cols] :=
  .mod .nat .scalarR a (.constNat n)

theorem eval_matrix_add (M : Algebra Word) {precision : Option ComputeDType} (s : State Word)
    {a b : Op .nat [rows,cols]} {f g : TileIndex [rows,cols]→Nat}
    (ha : FP.Structural.evalOp M precision a s=some f) (hb : FP.Structural.evalOp M precision b s=some g) :
    FP.Structural.evalOp M precision (matrixAdd a b) s=some (fun i=>f i+g i) := by
  simp only [matrixAdd,FP.Structural.evalOp.eq_31,ha,hb,Option.bind,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  all_goals rfl

theorem eval_matrix_scale (M : Algebra Word) {precision : Option ComputeDType} (s : State Word) (n : Nat)
    {a : Op .nat [rows,cols]} {f : TileIndex [rows,cols]→Nat}
    (ha : FP.Structural.evalOp M precision a s=some f) :
    FP.Structural.evalOp M precision (matrixScale a n) s=some (fun i=>f i*n) := by
  simp only [matrixScale,FP.Structural.evalOp.eq_33,FP.Structural.evalOp.eq_3,ha,Option.bind,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  all_goals rfl

theorem eval_matrix_quot (M : Algebra Word) {precision : Option ComputeDType} (s : State Word) (n : Nat)
    {a : Op .nat [rows,cols]} {f : TileIndex [rows,cols]→Nat}
    (ha : FP.Structural.evalOp M precision a s=some f) :
    FP.Structural.evalOp M precision (matrixQuot a n) s=some (fun i=>f i/n) := by
  simp only [matrixQuot,FP.Structural.evalOp.eq_34,FP.Structural.evalOp.eq_3,ha,Option.bind,numeric,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  all_goals rfl

theorem eval_matrix_rem (M : Algebra Word) {precision : Option ComputeDType} (s : State Word) (n : Nat)
    {a : Op .nat [rows,cols]} {f : TileIndex [rows,cols]→Nat}
    (ha : FP.Structural.evalOp M precision a s=some f) :
    FP.Structural.evalOp M precision (matrixRem a n) s=some (fun i=>f i%n) := by
  simp only [matrixRem,FP.Structural.evalOp.eq_96,FP.Structural.evalOp.eq_3,ha,Option.bind,numeric,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  all_goals rfl

def groupBase (key : RegName) (groups extent : Nat) : Op .nat [] :=
  .mul .nat .nil (.mod .nat .nil (.ref .nat [] key) (.constNat groups)) (.constNat extent)

def rowsWithBase (rows : Nat) (rowKey groupKey : RegName) (groups extent stride : Nat) :
    Op .nat [rows,1] :=
  .add .nat .scalarL (groupBase groupKey groups extent)
    (.mul .nat .scalarR (.expandDim 1 (.ref .nat [rows] rowKey)) (.constNat stride))

def matrixLine (rows cols : Nat) (rowKey colKey groupKey : RegName) (groups extent stride : Nat) :
    Op .nat [rows,cols] :=
  .add .nat (.consR (.consL .nil)) (rowsWithBase rows rowKey groupKey groups extent stride)
    (.expandDim 0 (.ref .nat [cols] colKey))

theorem matrix_line_eval (M : Algebra Word) {precision : Option ComputeDType} (s : State Word) (rows cols : Nat)
    (rowKey colKey groupKey : RegName) (groups extent stride g : Nat)
    (row : s.regs .nat [rows] rowKey=some (fun i=>i.1.val))
    (col : s.regs .nat [cols] colKey=some (fun i=>i.1.val))
    (group : s.regs .nat [] groupKey=some (fun _=>g)) :
    FP.Structural.evalOp M precision (matrixLine rows cols rowKey colKey groupKey groups extent stride) s=
      some (fun i=>g%groups*extent+i.1.val*stride+i.2.1.val) := by
  have groupVal : FP.Structural.evalOp M precision (groupBase groupKey groups extent) s=some (fun _=>g%groups*extent) := by
    simp only [groupBase,FP.Structural.evalOp.eq_33,FP.Structural.evalOp.eq_96,FP.Structural.evalOp.eq_9,FP.Structural.evalOp.eq_3,group,Option.bind,
      numeric,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex]
    rfl
  have rowVal : FP.Structural.evalOp M none
      (.mul .nat .scalarR (.expandDim 1 (.ref .nat [rows] rowKey)) (.constNat stride)) s=
      some (fun i=>i.1.val*stride) := by
    rw [FP.Structural.evalOp.eq_33]
    erw [FP.Structural.evalOp.eq_122 M precision s [rows] 1 (.ref .nat [rows] rowKey),FP.Structural.evalOp.eq_9,row,FP.Structural.evalOp.eq_3]
    rfl
  have fullRows : FP.Structural.evalOp M precision (rowsWithBase rows rowKey groupKey groups extent stride) s=
      some (fun i=>g%groups*extent+i.1.val*stride) := by
    simp only [rowsWithBase,FP.Structural.evalOp.eq_31,groupVal,rowVal,Option.bind,numeric,bop,
      Broadcast.leftIndex,Broadcast.rightIndex]
    erw [rowVal] <;> rfl
  have colVal : FP.Structural.evalOp M precision (.expandDim 0 (.ref .nat [cols] colKey)) s=
      some (fun i=>i.2.1.val) := by
    erw [FP.Structural.evalOp.eq_122 M precision s [cols] 0 (.ref .nat [cols] colKey),FP.Structural.evalOp.eq_9,col]
    rfl
  simp only [matrixLine,FP.Structural.evalOp.eq_31,fullRows,colVal,Option.bind,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  erw [colVal] <;> rfl

theorem matrix_line_safe (M : Algebra Word) {precision : Option ComputeDType} (b : RegionName→Nat) (s : State Word) (rows cols : Nat)
    (rowKey colKey groupKey : RegName) (groups extent stride : Nat) :
    Safety.safeOp M precision b s (matrixLine rows cols rowKey colKey groupKey groups extent stride) := by
  have sr : Safety.safeOp M precision b s (.expandDim 1 (.ref .nat [rows] rowKey)) := by
    rw [Safety.safeOp.eq_102 M precision b s [rows] 1 (.ref .nat [rows] rowKey),Safety.safeOp.eq_9]
    trivial
  have sc : Safety.safeOp M precision b s (.expandDim 0 (.ref .nat [cols] colKey)) := by
    rw [Safety.safeOp.eq_102 M precision b s [cols] 0 (.ref .nat [cols] colKey),Safety.safeOp.eq_9]
    trivial
  simp only [matrixLine,rowsWithBase,groupBase,Safety.safeOp.eq_28,Safety.safeOp.eq_30,Safety.safeOp.eq_34,
    Safety.safeOp.eq_3,Safety.safeOp.eq_9,sr,sc,and_self]
  exact ⟨⟨trivial,sr,trivial⟩,sc⟩

theorem run_bf16_load (M : Algebra Word) (s : State Word) (target : RegName)
    (r : Region .bf16) (padding : PaddingOption) (offset : Op .nat shape)
    (addr : TileIndex shape → Nat) (addresses : FP.Structural.evalOp M none offset s=some addr) :
    run M [.assign .bf16 shape target (.alg (.load .bf16 (.region r offset) .none padding))] s
      = some (s.setReg target .bf16 shape (fun i=>(s.mem (Region.cast r) (addr i)).read .bf16)) := by
  rw [run.eq_2,step.eq_2,evalExpr.eq_1,FP.Structural.evalOp.eq_78,addresses]
  simp only [run.eq_1,Option.map,Option.bind]
  all_goals rfl

theorem safe_bf16_load (M : Algebra Word) (s : State Word) (target : RegName)
    (r : Region .bf16) (padding : PaddingOption) (offset : Op .nat shape)
    (bounds : RegionName → Nat) (addr : TileIndex shape → Nat)
    (addresses : FP.Structural.evalOp M none offset s=some addr)
    (subexpression : Safety.safeOp M none bounds s offset)
    (backed : ∀ i, addr i < bounds (Region.cast r)) :
    Safety.traceSafeList M bounds
      [.assign .bf16 shape target (.alg (.load .bf16 (.region r offset) .none padding))] s := by
  rw [Safety.traceSafeList.eq_2,Safety.stepSafe.eq_2,Safety.safeExpr.eq_1,Safety.safeOp.eq_112]
  refine ⟨⟨subexpression,trivial,?_⟩,?_⟩
  · intro offsets actual i _
    rw [addresses] at actual
    cases actual
    exact backed i
  · split <;> simp only [Safety.traceSafeList.eq_1]

theorem run_fp32_load (M : Algebra Word) (s : State Word) (target : RegName)
    (r : Region .real) (padding : PaddingOption) (offset : Op .nat shape)
    (addr : TileIndex shape → Nat)
    (addresses : FP.Structural.evalOp M (some .fp32) offset s=some addr) :
    run M [.assign .real shape target (.compute (.load .fp32 (.region r offset) .none padding))] s
      = some (s.setReg target .real shape (fun i=>M.fp32Load ((s.mem (Region.cast r) (addr i)).read .real))) := by
  rw [run.eq_2,step.eq_2]
  change (do
    let t ← (do
      let v ← evalComputeOp M (.load .fp32 (.region r offset) .none padding) s
      pure (s.setReg target .real shape v))
    run M [] t) = _
  have loaded : FP.Structural.evalOp M (some .fp32) (.load .real (.region r offset) .none padding) s =
      some (fun i=> (s.mem (Region.cast r) (addr i)).read .real) := by
    erw [FP.Structural.evalOp.eq_78,addresses]
    rfl
  simp only [evalComputeOp,run.eq_1]
  erw [loaded] <;> rfl

theorem safe_fp32_load (M : Algebra Word) (s : State Word) (target : RegName)
    (r : Region .real) (padding : PaddingOption) (offset : Op .nat shape)
    (bounds : RegionName → Nat) (addr : TileIndex shape → Nat)
    (addresses : FP.Structural.evalOp M (some .fp32) offset s=some addr)
    (subexpression : Safety.safeOp M (some .fp32) bounds s offset)
    (backed : ∀ i, addr i < bounds (Region.cast r)) :
    Safety.traceSafeList M bounds
      [.assign .real shape target (.compute (.load .fp32 (.region r offset) .none padding))] s := by
  rw [Safety.traceSafeList.eq_2,Safety.stepSafe.eq_2]
  change Safety.safeCompute M bounds s (.load .fp32 (.region r offset) .none padding) ∧ _
  have loaded : Safety.safeOp M (some .fp32) bounds s (.load .real (.region r offset) .none padding) := by
    erw [Safety.safeOp.eq_112]
    refine ⟨subexpression,trivial,?_⟩
    intro offsets actual i _
    rw [addresses] at actual
    cases actual
    exact backed i
  have checked : Safety.safeCompute M bounds s (.load .fp32 (.region r offset) .none padding) := loaded
  refine ⟨checked,?_⟩
  split <;> simp only [Safety.traceSafeList.eq_1]

#axiomsClean run_fp32_load
#axiomsClean safe_fp32_load
#axiomsClean eval_matrix_add
#axiomsClean eval_matrix_scale
#axiomsClean eval_matrix_quot
#axiomsClean eval_matrix_rem
#axiomsClean matrix_line_eval
#axiomsClean matrix_line_safe
#axiomsClean run_bf16_load
#axiomsClean safe_bf16_load
end
end VeriTile.Triton.FP.FA4MLA
