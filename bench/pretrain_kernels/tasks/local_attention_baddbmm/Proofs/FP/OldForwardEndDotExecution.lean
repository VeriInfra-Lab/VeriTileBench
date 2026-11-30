import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardEndDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldForwardEndDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldForwardEndDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldForwardEndDotInputA s cur) (oldForwardEndDotInputB s cur)) i)

theorem oldForwardEndDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    (oldForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_left"=s.regs .bf16 [128,128] "r8_left" := by
  simp [oldForwardEndDotLoadBRun,State.setReg]

attribute [local irreducible] oldForwardEndDotPublish oldForwardEndDotLoadARun oldForwardEndDotLoadBRun

theorem oldForwardEndDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "vto_copy_1") (right : 262144≤bnd "input2")
    (output : 524288≤bnd "vbmm_1") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldForwardEndDotLoop (s.setReg "r8_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
      GroupFrame "vbmm_1" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_1" (dotOffset cur i)=oldForwardEndDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r8_group" .nat [] (fun _=>cur)
  have h : OldForwardEndDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldForwardEndDotLoadARun M active cur h
  have ha : OldForwardEndDotReady a.val cur := oldForwardEndDotLoadA_ready M active cur h
  let b := oldForwardEndDotLoadBRun M a.val cur ha
  have hb : OldForwardEndDotReady b.val cur := oldForwardEndDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldForwardEndDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldForwardEndDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldForwardEndDotInputA start cur
  let ys := oldForwardEndDotInputB start cur
  have oldX : oldForwardEndDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "vto_copy_1" (by decide) _
  have oldY : oldForwardEndDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r8_left"=some xs := by
    rw [oldForwardEndDot_keeps_left M a.val cur ha,oldForwardEndDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r8_right"=some ys := by
    rw [oldForwardEndDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldForwardEndDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldForwardEndDotLoadA active a.val :=
    ⟨a.property,oldForwardEndDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldForwardEndDotLoadB a.val b.val :=
    ⟨b.property,oldForwardEndDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldForwardEndDotCompute b.val f.val :=
    ⟨f.property,oldForwardEndDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldForwardEndDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldForwardEndDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldForwardEndDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldForwardEndDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldForwardEndDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "vto_copy_1") (right : 262144≤bounds "input2") (dest : 524288≤bounds "vbmm_1") :
    ∃ t, Trace (profile mla rest) bounds oldForwardEndDot.surfaceBody s t ∧
      GroupFrame "vbmm_1" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm_1" (dotOffset g i)=oldForwardEndDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldForwardEndDotPrepare M s
  have headTrace : Trace M bounds oldForwardEndDotHead s head.val :=
    ⟨head.property,oldForwardEndDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r8_row" "r8_col" "r8_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_1" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldForwardEndDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldForwardEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldForwardEndDotLoop (z.setReg "r8_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_1" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_1" (dotOffset cur i)=oldForwardEndDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldForwardEndDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r8_group" oldForwardEndDotLoop 32
    "vbmm_1" (oldForwardEndDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldForwardEndDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldForwardEndDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
