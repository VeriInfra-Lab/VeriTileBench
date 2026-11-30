import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldMlaForwardEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldMlaForwardEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldMlaForwardEndDotInputA s cur) (oldMlaForwardEndDotInputB s cur)) i)

theorem oldMlaForwardEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    (oldMlaForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [oldMlaForwardEndDotLoadBRun,State.setReg]

attribute [local irreducible] oldMlaForwardEndDotPublish oldMlaForwardEndDotLoadARun oldMlaForwardEndDotLoadBRun

theorem oldMlaForwardEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "vto_copy_1") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldMlaForwardEndDotLoop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_1" (dotOffset cur i)=oldMlaForwardEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : OldMlaForwardEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldMlaForwardEndDotLoadARun M active cur h
  have ha : OldMlaForwardEndDotReady a.val cur := oldMlaForwardEndDotLoadA_ready M active cur h
  let b := oldMlaForwardEndDotLoadBRun M a.val cur ha
  have hb : OldMlaForwardEndDotReady b.val cur := oldMlaForwardEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldMlaForwardEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldMlaForwardEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldMlaForwardEndDotInputA start cur
  let ys := oldMlaForwardEndDotInputB start cur
  have oldX : oldMlaForwardEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vto_copy_1" (by decide) _
  have oldY : oldMlaForwardEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [oldMlaForwardEndDot_keeps_left M a.val cur ha,oldMlaForwardEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [oldMlaForwardEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldMlaForwardEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldMlaForwardEndDotLoadA active a.val :=
    ⟨a.property,oldMlaForwardEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldMlaForwardEndDotLoadB a.val b.val :=
    ⟨b.property,oldMlaForwardEndDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldMlaForwardEndDotCompute b.val f.val :=
    ⟨f.property,oldMlaForwardEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldMlaForwardEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldMlaForwardEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldMlaForwardEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldMlaForwardEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldMlaForwardEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "vto_copy_1") (right : 131072≤bounds "input2") (dest : 131072≤bounds "vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds oldMlaForwardEndDot.surfaceBody s t ∧
      GroupFrame "vbmm_1" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_1" (dotOffset g i)=oldMlaForwardEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldMlaForwardEndDotPrepare M s
  have headTrace : Trace M bounds oldMlaForwardEndDotHead s head.val :=
    ⟨head.property,oldMlaForwardEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldMlaForwardEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M oldMlaForwardEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldMlaForwardEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_1" (dotOffset cur i)=oldMlaForwardEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldMlaForwardEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" oldMlaForwardEndDotLoop 8
    "vbmm_1" (oldMlaForwardEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldMlaForwardEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldMlaForwardEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
