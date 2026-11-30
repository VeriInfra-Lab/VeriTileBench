import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScoreDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldMlaForwardScoreDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldMlaForwardScoreDotStoredWord (profile mla rest)
    (oracle rest 128 192 128 (oldMlaForwardScoreDotInputA s cur) (oldMlaForwardScoreDotInputB s cur)) i)

theorem oldMlaForwardScoreDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    (oldMlaForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,192] "r2_left"=s.regs .bf16 [128,192] "r2_left" := by
  simp [oldMlaForwardScoreDotLoadBRun,State.setReg]

attribute [local irreducible] oldMlaForwardScoreDotPublish oldMlaForwardScoreDotLoadARun oldMlaForwardScoreDotLoadBRun

theorem oldMlaForwardScoreDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 196608≤bnd "input0") (right : 196608≤bnd "input1")
    (output : 131072≤bnd "vbmm") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldMlaForwardScoreDotLoop (s.setReg "r2_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
      GroupFrame "vbmm" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm" (dotOffset cur i)=oldMlaForwardScoreDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r2_group" .nat [] (fun _=>cur)
  have h : OldMlaForwardScoreDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldMlaForwardScoreDotLoadARun M active cur h
  have ha : OldMlaForwardScoreDotReady a.val cur := oldMlaForwardScoreDotLoadA_ready M active cur h
  let b := oldMlaForwardScoreDotLoadBRun M a.val cur ha
  have hb : OldMlaForwardScoreDotReady b.val cur := oldMlaForwardScoreDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldMlaForwardScoreDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldMlaForwardScoreDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldMlaForwardScoreDotInputA start cur
  let ys := oldMlaForwardScoreDotInputB start cur
  have oldX : oldMlaForwardScoreDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input0" (by decide) _
  have oldY : oldMlaForwardScoreDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input1" (by decide) _
  have lx : b.val.regs .bf16 [128,192] "r2_left"=some xs := by
    rw [oldMlaForwardScoreDot_keeps_left M a.val cur ha,oldMlaForwardScoreDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [192,128] "r2_right"=some ys := by
    rw [oldMlaForwardScoreDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 192 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldMlaForwardScoreDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldMlaForwardScoreDotLoadA active a.val :=
    ⟨a.property,oldMlaForwardScoreDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldMlaForwardScoreDotLoadB a.val b.val :=
    ⟨b.property,oldMlaForwardScoreDotLoadB_safe M a.val cur ha bnd right inside⟩
  have publish : Trace M bnd oldMlaForwardScoreDotCompute b.val f.val :=
    ⟨f.property,oldMlaForwardScoreDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldMlaForwardScoreDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldMlaForwardScoreDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldMlaForwardScoreDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldMlaForwardScoreDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldMlaForwardScoreDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 196608≤bounds "input0") (right : 196608≤bounds "input1") (dest : 131072≤bounds "vbmm") :
    ∃ t, Trace (profile mla rest) bounds oldMlaForwardScoreDot.surfaceBody s t ∧
      GroupFrame "vbmm" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm" (dotOffset g i)=oldMlaForwardScoreDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldMlaForwardScoreDotPrepare M s
  have headTrace : Trace M bounds oldMlaForwardScoreDotHead s head.val :=
    ⟨head.property,oldMlaForwardScoreDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 192 "r2_row" "r2_col" "r2_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldMlaForwardScoreDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M oldMlaForwardScoreDotLoop (z.setReg "r2_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldMlaForwardScoreDotLoop (z.setReg "r2_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm" (dotOffset cur i)=oldMlaForwardScoreDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldMlaForwardScoreDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r2_group" oldMlaForwardScoreDotLoop 8
    "vbmm" (oldMlaForwardScoreDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldMlaForwardScoreDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldMlaForwardScoreDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
