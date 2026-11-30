import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardScoreDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldForwardScoreDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldForwardScoreDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldForwardScoreDotInputA s cur) (oldForwardScoreDotInputB s cur)) i)

theorem oldForwardScoreDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    (oldForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r2_left"=s.regs .bf16 [128,128] "r2_left" := by
  simp [oldForwardScoreDotLoadBRun,State.setReg]

attribute [local irreducible] oldForwardScoreDotPublish oldForwardScoreDotLoadARun oldForwardScoreDotLoadBRun

theorem oldForwardScoreDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r2_row" "r2_col" "r2_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<32) (left : 524288≤bnd "input0") (right : 262144≤bnd "input1")
    (output : 524288≤bnd "vbmm") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldForwardScoreDotLoop (s.setReg "r2_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r2_row" "r2_col" "r2_lane" t ∧
      GroupFrame "vbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm" (dotOffset cur i)=oldForwardScoreDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r2_group" .nat [] (fun _=>cur)
  have h : OldForwardScoreDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldForwardScoreDotLoadARun M active cur h
  have ha : OldForwardScoreDotReady a.val cur := oldForwardScoreDotLoadA_ready M active cur h
  let b := oldForwardScoreDotLoadBRun M a.val cur ha
  have hb : OldForwardScoreDotReady b.val cur := oldForwardScoreDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldForwardScoreDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldForwardScoreDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldForwardScoreDotInputA start cur
  let ys := oldForwardScoreDotInputB start cur
  have oldX : oldForwardScoreDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : oldForwardScoreDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r2_left"=some xs := by
    rw [oldForwardScoreDot_keeps_left M a.val cur ha,oldForwardScoreDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r2_right"=some ys := by
    rw [oldForwardScoreDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldForwardScoreDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldForwardScoreDotLoadA active a.val :=
    ⟨a.property,oldForwardScoreDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldForwardScoreDotLoadB a.val b.val :=
    ⟨b.property,oldForwardScoreDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldForwardScoreDotCompute b.val f.val :=
    ⟨f.property,oldForwardScoreDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldForwardScoreDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldForwardScoreDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldForwardScoreDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldForwardScoreDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldForwardScoreDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 524288≤bounds "input0") (right : 262144≤bounds "input1") (dest : 524288≤bounds "vbmm") :
    ∃ t, Trace (profile mla rest) bounds oldForwardScoreDot.surfaceBody s t ∧
      GroupFrame "vbmm" 0 32 s t ∧
      ∀ g, g < 32 → ∀ i, t.mem "vbmm" (dotOffset g i)=oldForwardScoreDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldForwardScoreDotPrepare M s
  have headTrace : Trace M bounds oldForwardScoreDotHead s head.val :=
    ⟨head.property,oldForwardScoreDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r2_row" "r2_col" "r2_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldForwardScoreDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<32) (inv : invariant z) :
      ∃ u, run M oldForwardScoreDotLoop (z.setReg "r2_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldForwardScoreDotLoop (z.setReg "r2_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm" (dotOffset cur i)=oldForwardScoreDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldForwardScoreDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r2_group" oldForwardScoreDotLoop 32
    "vbmm" (oldForwardScoreDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldForwardScoreDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldForwardScoreDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
