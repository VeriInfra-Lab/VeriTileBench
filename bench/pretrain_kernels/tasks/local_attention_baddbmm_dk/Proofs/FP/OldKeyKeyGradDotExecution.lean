import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldKeyKeyGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldKeyKeyGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldKeyKeyGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldKeyKeyGradDotInputA s cur) (oldKeyKeyGradDotInputB s cur)) i)

theorem oldKeyKeyGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    (oldKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_left"=s.regs .bf16 [128,128] "r12_left" := by
  simp [oldKeyKeyGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldKeyKeyGradDotPublish oldKeyKeyGradDotLoadARun oldKeyKeyGradDotLoadBRun

theorem oldKeyKeyGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r12_row" "r12_col" "r12_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input0") (right : 524288≤bnd "vmul_1")
    (output : 524288≤bnd "vbmm_3") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldKeyKeyGradDotLoop (s.setReg "r12_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r12_row" "r12_col" "r12_lane" t ∧
      GroupFrame "vbmm_3" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_3" (dotOffset cur i)=oldKeyKeyGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r12_group" .nat [] (fun _=>cur)
  have h : OldKeyKeyGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldKeyKeyGradDotLoadARun M active cur h
  have ha : OldKeyKeyGradDotReady a.val cur := oldKeyKeyGradDotLoadA_ready M active cur h
  let b := oldKeyKeyGradDotLoadBRun M a.val cur ha
  have hb : OldKeyKeyGradDotReady b.val cur := oldKeyKeyGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldKeyKeyGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldKeyKeyGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldKeyKeyGradDotInputA start cur
  let ys := oldKeyKeyGradDotInputB start cur
  have oldX : oldKeyKeyGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : oldKeyKeyGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "vmul_1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r12_left"=some xs := by
    rw [oldKeyKeyGradDot_keeps_left M a.val cur ha,oldKeyKeyGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r12_right"=some ys := by
    rw [oldKeyKeyGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldKeyKeyGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldKeyKeyGradDotLoadA active a.val :=
    ⟨a.property,oldKeyKeyGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldKeyKeyGradDotLoadB a.val b.val :=
    ⟨b.property,oldKeyKeyGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd oldKeyKeyGradDotCompute b.val f.val :=
    ⟨f.property,oldKeyKeyGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldKeyKeyGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldKeyKeyGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldKeyKeyGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldKeyKeyGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldKeyKeyGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input0") (right : 524288≤bounds "vmul_1") (dest : 524288≤bounds "vbmm_3") :
    ∃ t, Trace (profile mla rest) bounds oldKeyKeyGradDot.surfaceBody s t ∧
      GroupFrame "vbmm_3" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm_3" (dotOffset g i)=oldKeyKeyGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldKeyKeyGradDotPrepare M s
  have headTrace : Trace M bounds oldKeyKeyGradDotHead s head.val :=
    ⟨head.property,oldKeyKeyGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r12_row" "r12_col" "r12_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_3" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldKeyKeyGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldKeyKeyGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldKeyKeyGradDotLoop (z.setReg "r12_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_3" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_3" (dotOffset cur i)=oldKeyKeyGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldKeyKeyGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r12_group" oldKeyKeyGradDotLoop 32
    "vbmm_3" (oldKeyKeyGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldKeyKeyGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldKeyKeyGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
