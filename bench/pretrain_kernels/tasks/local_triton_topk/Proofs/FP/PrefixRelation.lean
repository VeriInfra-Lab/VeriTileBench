import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 4700000

structure SharedWrite {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName→Nat)
    (lc rc : List ComputeStmt) (lReg rReg : RegionName) (n : Nat) (s t : State α) where
  left : State α
  right : State α
  leftTrace : Trace M bounds lc s left
  rightTrace : Trace M bounds rc t right
  leftFrame : Frames [(lReg,n)] s left
  rightFrame : Frames [(rReg,n)] t right
  writeAgreement : Agree n left right lReg rReg

theorem SharedWrite.unchanged {α : Type} [Inhabited α] {M : Algebra α} {b : RegionName→Nat}
    {lc rc : List ComputeStmt} {u v : RegionName} {n : Nat} {s t : State α}
    (w : SharedWrite M b lc rc u v n s t) (l r : RegionName)
    (hl : l ≠ u) (hr : r ≠ v) (m : Nat) (agree : Agree m s t l r) :
    Agree m w.left w.right l r := by
  intro i
  have lOutside : Outside [(u,n)] l i.val := by
    intro x member
    simp only [List.mem_singleton] at member
    subst x
    exact Or.inl hl
  have rOutside : Outside [(v,n)] r i.val := by
    intro x member
    simp only [List.mem_singleton] at member
    subst x
    exact Or.inl hr
  exact (w.leftFrame l i.val lOutside).trans ((agree i).trans (w.rightFrame r i.val rOutside).symm)

attribute [local irreducible] nanRun flagsRun cleanRun

theorem nan_pair {α : Type} [Inhabited α] (M : Algebra α) (d e : Scratch) (b : RegionName→Nat)
    (l : 1≤b d.nan) (r : 1≤b e.nan) (s t : State α) :
    Nonempty (SharedWrite M b (stage0 d).surfaceBody (stage0 e).surfaceBody d.nan e.nan 1 s t) := by
  let a := nanRun M d s
  let c := nanRun M e t
  refine ⟨⟨a.val,c.val,⟨a.property,nan_safe M d s b l⟩,⟨c.property,nan_safe M e t b r⟩,
    ?_,?_,same_nan M d e s t⟩⟩
  · intro q i out
    exact nan_frame M d s q i (out (d.nan,1) (by simp))
  · intro q i out
    exact nan_frame M e t q i (out (e.nan,1) (by simp))

theorem flags_pair {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat) (input : 1048576≤b "input0")
    (l : n≤b d.isnan) (r : n≤b e.isnan) (s t : State α)
    (v : Agree 1048576 s t "input0" "input0") :
    Nonempty (SharedWrite (model rest eq lt) b (flagsCode n d).surfaceBody (flagsCode n e).surfaceBody
      d.isnan e.isnan n s t) := by
  let a := flagsRun n rest eq lt d s
  let c := flagsRun n rest eq lt e t
  refine ⟨⟨a.val,c.val,⟨a.property,flags_safe n rest eq lt d s b input l⟩,
    ⟨c.property,flags_safe n rest eq lt e t b input r⟩,?_,?_,same_flags n rest eq lt d e s t v⟩⟩
  · intro q i out
    exact flags_frame n rest eq lt d s q i (out (d.isnan,n) (by simp))
  · intro q i out
    exact flags_frame n rest eq lt e t q i (out (e.isnan,n) (by simp))

theorem clean_pair {α : Type} [Inhabited α] (n : Nat) (M : Algebra α)
    (d e : Scratch) (b : RegionName→Nat) (x : PrefixBounds d b) (y : PrefixBounds e b)
    (l : n≤b d.clean) (r : n≤b e.clean) (s t : State α)
    (input : Agree 1048576 s t "input0" "input0") (flags : Agree 1048576 s t d.isnan e.isnan)
    (lit : Agree 1 s t d.nan e.nan) :
    Nonempty (SharedWrite M b (cleanCode n d).surfaceBody (cleanCode n e).surfaceBody
      d.clean e.clean n s t) := by
  let a := cleanRun n M d s
  let c := cleanRun n M e t
  refine ⟨⟨a.val,c.val,⟨a.property,clean_safe n M d s b x.input x.flags x.nan l⟩,
    ⟨c.property,clean_safe n M e t b y.input y.flags y.nan r⟩,?_,?_,same_clean n M d e s t input flags lit⟩⟩
  · intro q i out
    exact clean_frame n M d s q i (out (d.clean,n) (by simp))
  · intro q i out
    exact clean_frame n M e t q i (out (e.clean,n) (by simp))

theorem first_three_pair {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat) (xb : PrefixBounds d b) (yb : PrefixBounds e b)
    (xd : PrefixNames d) (yd : PrefixNames e) (s t : State α)
    (init : Agree 1048576 s t "input0" "input0") :
    ∃ l r, Trace (model rest eq lt) b (firstThree d) s l ∧ Trace (model rest eq lt) b (firstThree e) t r ∧
      Frames (firstThreeWrites d) s l ∧ Frames (firstThreeWrites e) t r ∧ Agree 1048576 l r d.clean e.clean := by
  let M := model rest eq lt
  obtain ⟨nan⟩ := nan_pair M d e b xb.nan yb.nan s t
  have inputs0 := nan.unchanged "input0" "input0" xd.inputNan yd.inputNan 1048576 init
  obtain ⟨flags⟩ := flags_pair 1048576 rest eq lt d e b xb.input xb.flags yb.flags nan.left nan.right inputs0
  have inputs1 := flags.unchanged "input0" "input0" xd.inputFlags yd.inputFlags 1048576 inputs0
  have literals := flags.unchanged d.nan e.nan xd.nanFlag yd.nanFlag 1 nan.writeAgreement
  obtain ⟨prepared⟩ := clean_pair 1048576 M d e b xb yb xb.clean yb.clean flags.left flags.right
    inputs1 flags.writeAgreement literals
  have flagsL : Trace M b (stage1 d).surfaceBody nan.left flags.left := by
    rw [flags_code]
    exact flags.leftTrace
  have flagsR : Trace M b (stage1 e).surfaceBody nan.right flags.right := by
    rw [flags_code]
    exact flags.rightTrace
  have cleanL : Trace M b (stage2 d).surfaceBody flags.left prepared.left := by
    rw [clean_code]
    exact prepared.leftTrace
  have cleanR : Trace M b (stage2 e).surfaceBody flags.right prepared.right := by
    rw [clean_code]
    exact prepared.rightTrace
  exact ⟨prepared.left,prepared.right,(nan.leftTrace.concat flagsL).concat cleanL,
    (nan.rightTrace.concat flagsR).concat cleanR,
    (nan.leftFrame.append flags.leftFrame).append prepared.leftFrame,
    (nan.rightFrame.append flags.rightFrame).append prepared.rightFrame,prepared.writeAgreement⟩

#axiomsClean first_three_pair
end
end VeriTile.Triton.FP.StableTopKScratch
