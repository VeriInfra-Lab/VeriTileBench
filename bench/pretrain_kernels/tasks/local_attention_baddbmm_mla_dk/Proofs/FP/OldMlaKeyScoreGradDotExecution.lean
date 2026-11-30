import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradDotCompute
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def oldMlaKeyScoreGradDotMatrix (mla : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (cur : Nat) (i : TileIndex [128,128]) : Cell Carrier :=
  Cell.mk .bf16 (oldMlaKeyScoreGradDotStoredWord (profile mla rest)
    (oracle rest 128 128 128 (oldMlaKeyScoreGradDotInputA s cur) (oldMlaKeyScoreGradDotInputB s cur)) i)

theorem oldMlaKeyScoreGradDot_keeps_left (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    (oldMlaKeyScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r7_left"=s.regs .bf16 [128,128] "r7_left" := by
  simp [oldMlaKeyScoreGradDotLoadBRun,State.setReg]

attribute [local irreducible] oldMlaKeyScoreGradDotPublish oldMlaKeyScoreGradDotLoadARun oldMlaKeyScoreGradDotLoadBRun

theorem oldMlaKeyScoreGradDot_iterates (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (start : State Carrier) (bnd : RegionName→Nat)
    (axes : DotAxes 128 "r7_row" "r7_col" "r7_lane" s)
    (reads : ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, s.mem region i=start.mem region i)
    (inside : cur<8) (left : 131072≤bnd "input3") (right : 131072≤bnd "input2")
    (output : 131072≤bnd "vbmm_2") :
    let M := profile mla rest
    ∃ t, Trace M bnd oldMlaKeyScoreGradDotLoop (s.setReg "r7_group" .nat [] (fun _=>cur)) t ∧
      DotAxes 128 "r7_row" "r7_col" "r7_lane" t ∧
      GroupFrame "vbmm_2" cur (cur+1) s t ∧
      ∀ i, t.mem "vbmm_2" (dotOffset cur i)=oldMlaKeyScoreGradDotMatrix mla rest start cur i := by
  let M := profile mla rest
  let active := s.setReg "r7_group" .nat [] (fun _=>cur)
  have h : OldMlaKeyScoreGradDotReady active cur := by
    constructor
    · constructor <;> simp [active,State.setReg,axes.row,axes.lane,axes.col]
    · simp [active,State.setReg]
  let a := oldMlaKeyScoreGradDotLoadARun M active cur h
  have ha : OldMlaKeyScoreGradDotReady a.val cur := oldMlaKeyScoreGradDotLoadA_ready M active cur h
  let b := oldMlaKeyScoreGradDotLoadBRun M a.val cur ha
  have hb : OldMlaKeyScoreGradDotReady b.val cur := oldMlaKeyScoreGradDotLoadB_ready M a.val cur ha
  have aMem : a.val.mem=s.mem := oldMlaKeyScoreGradDotLoadA_mem M active cur h
  have bMem : b.val.mem=s.mem := (oldMlaKeyScoreGradDotLoadB_mem M a.val cur ha).trans aMem
  let xs := oldMlaKeyScoreGradDotInputA start cur
  let ys := oldMlaKeyScoreGradDotInputB start cur
  have oldX : oldMlaKeyScoreGradDotInputA active cur=xs := by
    funext i
    apply congrArg (Cell.read .bf16)
    exact reads "input3" (by decide) _
  have oldY : oldMlaKeyScoreGradDotInputB a.val cur=ys := by
    funext i
    apply congrArg (Cell.read .bf16)
    rw [aMem]
    exact reads "input2" (by decide) _
  have lx : b.val.regs .bf16 [128,128] "r7_left"=some xs := by
    rw [oldMlaKeyScoreGradDot_keeps_left M a.val cur ha,oldMlaKeyScoreGradDotLoadA_reg M active cur h,oldX]
  have ly : b.val.regs .bf16 [128,128] "r7_right"=some ys := by
    rw [oldMlaKeyScoreGradDotLoadB_reg M a.val cur ha,oldY]
  let z := oracle rest 128 128 128 xs ys
  have compute (prec : Option ComputeDType) :
      M.dotTyped prec .bf16 .bf16 .fp32 {} (batch:=[]) xs ys=some z :=
    dot_supported mla rest prec xs ys
  let f := oldMlaKeyScoreGradDotPublish M b.val cur hb xs ys z lx ly compute
  have readA : Trace M bnd oldMlaKeyScoreGradDotLoadA active a.val :=
    ⟨a.property,oldMlaKeyScoreGradDotLoadA_safe M active cur h bnd left⟩
  have readB : Trace M bnd oldMlaKeyScoreGradDotLoadB a.val b.val :=
    ⟨b.property,oldMlaKeyScoreGradDotLoadB_safe M a.val cur ha bnd right⟩
  have publish : Trace M bnd oldMlaKeyScoreGradDotCompute b.val f.val :=
    ⟨f.property,oldMlaKeyScoreGradDot_publish_safe M b.val cur hb xs ys z lx ly compute bnd inside output⟩
  refine ⟨f.val,?_,oldMlaKeyScoreGradDot_publish_axes M b.val cur hb xs ys z lx ly compute,?_,
    oldMlaKeyScoreGradDot_publish_cell M b.val cur hb xs ys z lx ly compute⟩
  · rw [oldMlaKeyScoreGradDot_parts]
    exact readA.concat (readB.concat publish)
  · intro r i outside
    exact (oldMlaKeyScoreGradDot_publish_frame M b.val cur hb xs ys z lx ly compute r i outside).trans
      (congrFun (congrFun bMem r) i)

theorem oldMlaKeyScoreGradDot_execution (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (bounds : RegionName→Nat)
    (left : 131072≤bounds "input3") (right : 131072≤bounds "input2") (dest : 131072≤bounds "vbmm_2") :
    ∃ t, Trace (profile mla rest) bounds oldMlaKeyScoreGradDot.surfaceBody s t ∧
      GroupFrame "vbmm_2" 0 8 s t ∧
      ∀ g, g < 8 → ∀ i, t.mem "vbmm_2" (dotOffset g i)=oldMlaKeyScoreGradDotMatrix mla rest s g i := by
  let M := profile mla rest
  let head := oldMlaKeyScoreGradDotPrepare M s
  have headTrace : Trace M bounds oldMlaKeyScoreGradDotHead s head.val :=
    ⟨head.property,oldMlaKeyScoreGradDot_setup_safe M s bounds⟩
  let invariant : State Carrier→Prop := fun t=>
    DotAxes 128 "r7_row" "r7_col" "r7_lane" t ∧
    ∀ region : RegionName, region ≠ "vbmm_2" → ∀ i, t.mem region i=s.mem region i
  have initially : invariant head.val := ⟨oldMlaKeyScoreGradDot_axes M s,fun _ _ _=>rfl⟩
  have stepper (cur : Nat) (z : State Carrier) (inside : cur<8) (inv : invariant z) :
      ∃ u, run M oldMlaKeyScoreGradDotLoop (z.setReg "r7_group" .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M bounds oldMlaKeyScoreGradDotLoop (z.setReg "r7_group" .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame "vbmm_2" cur (cur+1) z u ∧
        ∀ i, u.mem "vbmm_2" (dotOffset cur i)=oldMlaKeyScoreGradDotMatrix mla rest s cur i := by
    obtain ⟨u,trace,axes,frame,words⟩ :=
      oldMlaKeyScoreGradDot_iterates mla rest z cur s bounds inv.1 inv.2 inside left right dest
    refine ⟨u,trace.ran,trace.safe,⟨axes,?_⟩,frame,words⟩
    intro r ne i
    exact (frame r i (Or.inl ne)).trans (inv.2 r ne i)
  obtain ⟨t,ran,safe,_,frame,words⟩ := group_range M bounds "r7_group" oldMlaKeyScoreGradDotLoop 8
    "vbmm_2" (oldMlaKeyScoreGradDotMatrix mla rest s) invariant stepper 0 (by decide) head.val initially
  refine ⟨t,?_,?_,fun g below i=>words g (Nat.zero_le _) below i⟩
  · rw [oldMlaKeyScoreGradDot_split]
    exact headTrace.concat (Trace.rangeStmt ran safe)
  · exact frame

#axiomsClean oldMlaKeyScoreGradDot_execution
end
end VeriTile.Triton.FP.BaddbmmMask
