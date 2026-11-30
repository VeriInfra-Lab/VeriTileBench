import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SourcePrefix
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.StaticRegionFrame
open VeriTile Triton FP.Structural

noncomputable section

/-- The memory writes of these flat statements have a statically fixed destination. -/
inductive Avoids (watched : RegionName) : ComputeStmt → Prop
  | assign (dtype : AlgDType) (shape : TileShape) (name : RegName)
      (value : ComputeExpr dtype shape) :
      Avoids watched (.assign dtype shape name value)
  | assignAlg (dtype : AlgDType) (shape : TileShape) (name : RegName)
      (value : Op dtype shape) :
      Avoids watched (.alg (.assign dtype shape name value))
  | store (dtype : AlgDType) (shape : TileShape) (region : Region dtype)
      (offset : Op .nat shape) (value : ComputeExpr dtype shape) (mask : MaskOpt dtype shape)
      (different : watched ≠ Region.cast region) :
      Avoids watched (.store dtype shape (.region region offset) value mask)
  | storeAdd (dtype : AlgDType) (shape out : TileShape) {pointerDType : TileDType}
      (region : Region pointerDType)
      (bc : Broadcast [] shape out) (offset : Op .nat shape)
      (value : ComputeExpr dtype out) (mask : MaskOpt dtype out)
      (different : watched ≠ Region.cast region) :
      Avoids watched (.store dtype out (.ptr (.ptrAdd bc (.ptrBase region) offset)) value mask)

private theorem masked_writes {α : Type} (watched destination : RegionName) (address : Nat)
    (different : watched ≠ destination) (offset : ι → Nat) (active : ι → Bool)
    (word : ι → Cell α) (lanes : List ι) (s : State α) :
    (lanes.foldl (fun t i => if active i then t.write destination (offset i) (word i) else t)
      s).mem watched address = s.mem watched address := by
  induction lanes generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    cases h : active j
    · rfl
    · simp only [if_true]
      exact State.write_other _ _ _ _ _ _ (Or.inl different)

private theorem step_frame {α : Type} [Inhabited α] (M : Algebra α)
    {watched : RegionName} {code : ComputeStmt} (known : Avoids watched code)
    {s t : State α} (executed : step M code s = some t) (address : Nat) :
    t.mem watched address = s.mem watched address := by
  cases known with
  | assign dtype shape name value =>
    simp only [step] at executed
    cases hv : evalExpr M value s <;> simp [hv] at executed
    subst t
    rfl
  | assignAlg dtype shape name value =>
    simp only [step, stepAlg] at executed
    cases hv : FP.Structural.evalOp M none value s <;> simp [hv] at executed
    subst t
    rfl
  | store dtype shape destination offset value mask different =>
    simp only [step] at executed
    generalize hv : evalExpr M value s = v at executed
    cases v with
    | none => simp at executed
    | some values =>
      cases he : FP.Structural.evalOp M none offset s with
      | none => simp [store,he] at executed
      | some offsets =>
        cases mask <;> simp [store,he] at executed
        · subst t
          exact masked_writes watched _ address different offsets (fun _ => Bool.true)
            (fun i => Cell.mk dtype (values i)) _ s
        · rename_i mask
          cases ha : FP.Structural.evalOp M none mask s <;> simp [ha] at executed
          subst t
          exact masked_writes watched _ address different offsets _
            (fun i => Cell.mk dtype (values i)) _ s
        · rename_i mask other
          cases ha : FP.Structural.evalOp M none mask s <;> simp [ha] at executed
          subst t
          exact masked_writes watched _ address different offsets _
            (fun i => Cell.mk dtype (values i)) _ s
  | storeAdd dtype shape out destination bc offset value mask different =>
    simp only [step] at executed
    generalize hv : evalExpr M value s = v at executed
    cases v with
    | none => simp at executed
    | some values =>
      have add_base : FP.Structural.evalOp M none (.ptrAdd bc (.ptrBase destination) offset) s =
          (FP.Structural.evalOp M none offset s).map (fun offsets i => (Region.cast destination, offsets (bc.rightIndex i))) := by
        have base : FP.Structural.evalOp M none (.ptrBase destination) s =
            some (fun _ => ((Region.cast destination : RegionName), 0)) := by
          rw [evalOp_unfold]
        rw [evalOp_unfold]
        change (do
          let p ← FP.Structural.evalOp M none (.ptrBase destination) s
          let v ← FP.Structural.evalOp M none offset s
          pure (FP.Structural.bop (fun (q : RegionName × Nat) (j : Nat) => (q.1, q.2 + j)) bc p v)) = _
        rw [base]
        cases FP.Structural.evalOp M none offset s with
        | none => rfl
        | some offsets =>
          change some (FP.Structural.bop _ bc (fun _ => (Region.cast destination, 0)) offsets) = some _
          apply congrArg some
          funext i
          change ((Region.cast destination : RegionName), 0 + offsets (bc.rightIndex i)) = _
          rw [Nat.zero_add]
      cases he : FP.Structural.evalOp M none offset s with
      | none => simp [store,add_base,he] at executed
      | some offsets =>
        cases mask <;> simp [store,add_base,he] at executed
        · subst t
          exact masked_writes watched _ address different (fun i => offsets (bc.rightIndex i))
            (fun _ => Bool.true) (fun i => Cell.mk dtype (values i)) _ s
        · rename_i mask
          cases ha : FP.Structural.evalOp M none mask s <;> simp [ha] at executed
          subst t
          exact masked_writes watched _ address different (fun i => offsets (bc.rightIndex i))
            _ (fun i => Cell.mk dtype (values i)) _ s
        · rename_i mask other
          cases ha : FP.Structural.evalOp M none mask s <;> simp [ha] at executed
          subst t
          exact masked_writes watched _ address different (fun i => offsets (bc.rightIndex i))
            _ (fun i => Cell.mk dtype (values i)) _ s

theorem run_frame {α : Type} [Inhabited α] (M : Algebra α)
    {watched : RegionName} {code : List ComputeStmt}
    (known : ∀ stmt ∈ code, Avoids watched stmt) {s t : State α}
    (executed : run M code s = some t) (address : Nat) :
    t.mem watched address = s.mem watched address := by
  induction code generalizing s with
  | nil =>
    simp [run] at executed
    subst t
    rfl
  | cons head tail ih =>
    rw [run] at executed
    cases h : step M head s with
    | none => simp [h] at executed
    | some mid =>
      simp [h] at executed
      exact (ih (fun stmt present => known stmt (List.mem_cons_of_mem _ present)) executed).trans
        (step_frame M (known head (by simp)) h address)

/-- Decide only destinations represented by the preceding semantic frame lemma. -/
def avoidsRegion (watched : RegionName) : ComputeStmt → Bool
  | .assign .. | .alg (.assign ..) => Bool.true
  | .store _ _ (.region region _) _ _ => decide (watched ≠ Region.cast region)
  | .store _ _ (.ptr (.ptrAdd _ (.ptrBase region) _)) _ _ =>
      decide (watched ≠ Region.cast region)
  | _ => Bool.false

theorem of_avoidsRegion (watched : RegionName) (stmt : ComputeStmt)
    (checked : avoidsRegion watched stmt = Bool.true) : Avoids watched stmt := by
  unfold avoidsRegion at checked
  split at checked
  · exact Avoids.assign _ _ _ _
  · exact Avoids.assignAlg _ _ _ _
  · exact Avoids.store _ _ _ _ _ _ (of_decide_eq_true checked)
  · exact Avoids.storeAdd _ _ _ _ _ _ _ _ (of_decide_eq_true checked)
  · contradiction

theorem run_preserves {α : Type} [Inhabited α] (M : Algebra α)
    {watched : RegionName} {code : List ComputeStmt}
    (checked : code.all (avoidsRegion watched) = Bool.true)
    {s t : State α} (runCode : run M code s = some t) (address : Nat) :
    t.mem watched address = s.mem watched address :=
  run_frame M (fun stmt present => of_avoidsRegion watched stmt
    (List.all_eq_true.mp checked stmt present)) runCode address

#axiomsClean run_preserves
#axiomsClean run_frame
#axiomsClean of_avoidsRegion

end
end VeriTile.Triton.FP.StaticRegionFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile Triton
open VeriTile.Triton.FP.StaticRegionFrame

set_option maxRecDepth 15500 in
theorem original_prefix_avoids :
    (Kernels.original.surfaceBody.take 80).all (avoidsRegion "parameter7") = Bool.true := rfl

set_option maxRecDepth 15500 in
theorem candidate_prefix_avoids :
    (Kernels.candidate.surfaceBody.take 80).all (avoidsRegion "parameter7") = Bool.true := rfl

#axiomsClean original_prefix_avoids
#axiomsClean candidate_prefix_avoids

end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
