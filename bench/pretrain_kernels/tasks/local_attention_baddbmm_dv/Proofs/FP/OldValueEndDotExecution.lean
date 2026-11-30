import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldValueEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldValueEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldValueEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldValueEndDotInputA s cur) (oldValueEndDotInputB s cur)) i)

theorem oldValueEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    (oldValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [oldValueEndDotLoadBRun,State.setReg]

attribute [local irreducible] oldValueEndDotPublish oldValueEndDotLoadARun oldValueEndDotLoadBRun

theorem oldValueEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "vto_copy_1") (right : 524288≤bnd "input2")
    (output : 524288≤bnd "vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldValueEndDotLoop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_2" (dotOffset cur i)=oldValueEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : OldValueEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldValueEndDotLoadARun M active cur h
  have ha : OldValueEndDotReady a.val cur := oldValueEndDotLoadA_ready M active cur h
  let b := oldValueEndDotLoadBRun M a.val cur ha
  have hb : OldValueEndDotReady b.val cur := oldValueEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldValueEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldValueEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldValueEndDotInputA start cur
  let ys := oldValueEndDotInputB start cur
  have oldX : oldValueEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vto_copy_1" (by decide) _
  have oldY : oldValueEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [oldValueEndDot_keeps_left M a.val cur ha,oldValueEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [oldValueEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldValueEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldValueEndDotLoadA active a.val :=
    ⟨a.property,oldValueEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldValueEndDotLoadB a.val b.val :=
    ⟨b.property,oldValueEndDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd oldValueEndDotCompute b.val f.val :=
    ⟨f.property,oldValueEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldValueEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldValueEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldValueEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldValueEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldValueEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "vto_copy_1") (right : 524288≤bounds "input2") (dest : 524288≤bounds "vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds oldValueEndDot.surfaceBody s t ∧
      GroupFrame "vbmm_2" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm_2" (dotOffset g i)=oldValueEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldValueEndDotPrepare M s
  have headTrace : Trace M bounds oldValueEndDotHead s head.val :=
    ⟨head.property,oldValueEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldValueEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldValueEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldValueEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_2" (dotOffset cur i)=oldValueEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldValueEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" oldValueEndDotLoop 32
    "vbmm_2" (oldValueEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldValueEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldValueEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
